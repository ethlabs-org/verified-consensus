module
public import ConsensusLeanTest.Layers.Slots.TodayRunResults
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastExpiry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Frame

public section

/-! # Both nodes keep the same locks

`SameLocks` survives all that happens to locks:

* `locks_move`: a node moves its locks for a vote or a proposal, here by `keeper.move` and today by
  `unlock`. Then `Settled` holds, which the heads need.
* `locks_count`: it counts a slot, saves the result and writes new locks, here by `State.count` and
  today by `updateConfirmation`.
* `locks_restart`: it restarts.

With optimistic confirmation off nothing else writes a lock (`optimistic_off`).

Both sides move a lock back to the highest block below it that can stay, and `SameLocks.moved` says
that this keeps them the same (`MovesTo`). The rules for new locks differ at two points, and it
makes no difference:

* Today only the highest live lock is asked whether it conflicts with a new fast lock, and here all
  are. All live locks lie on one chain, so the answer is the same (`conflicts_iff`).
* Today a new slow lock too must not conflict with a live lock, and here nothing is asked. It lies
  below the results of the last `k` slots, and so does each live lock below that of its own slot, so
  they never conflict (`slow_free`).

This uses what is known of today's locks: `LocksIn` and `SavedIn`. The three steps keep these too.
The votes that oppose a lock must be of the committee, since the count here leaves out all
others. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Framed

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} [Ordered S rho hn]
  {c Y η : Time} {n n' : NodeState (goldilocksNode (par E S hn))}
  {m m' : TodayCalls.State (protocol S rho hn c Y η)} {T : Nat} {t : Time}

/-! ## Later, fewer locks matter -/

theorem SameLocks.mono (h : SameLocks c Y η n T m) {T' : Nat} (hT : T ≤ T') :
    SameLocks c Y η n T' m where
  fast i L hr hl := h.fast i L hr (by omega)
  slow i last C hC hr hl := h.slow i last C hC hr (by omega)
  passed := h.passed
  results i hi := h.results i (by omega)

/-- Today's locks that matter are on blocks of the frame. -/
theorem SameLocks.in_tree (h : SameLocks c Y η n T m) (hs : Sees S rho hn n.fg.toFrame m.known)
    {l : AC.Lock} (hl : l ∈ n.ac.locks) (he : (T - 1) / 4 ≤ l.expiry)
    (hr : m.known.root ≤ ⟨l.block⟩) : ∃ B ∈ n.fg.toFrame.tree, B.root = l.block := by
  obtain ⟨b, i, f, x⟩ := l
  cases f with
  | true =>
    have hL := (h.fast i ⟨"fast", ⟨b⟩, x⟩ hr he rfl).2 hl
    exact (hs.chains ⟨b⟩).1 ⟨(h.passed _ _ hL).2, hr⟩
  | false =>
    by_cases hb : (⟨b⟩ : Name S rho hn) = ⊥
    · have e : (⟨n.fg.toFrame.F.root⟩ : Name S rho hn) = ⟨b⟩ :=
        hs.root.symm.trans (le_antisymm hr (hb ▸ bot_le))
      exact ⟨_, hs.ok.rooted.1, congrArg Name.root e⟩
    obtain ⟨L, hL, -, -, hbL⟩ := (h.slow i x ⟨b⟩ hb hr he).2 ⟨⟨b⟩, le_rfl, hl⟩
    exact (hs.chains ⟨b⟩).1 ⟨hs.down _ (h.passed _ _ hL).2 _ hbL, hr⟩

/-! ## Moving locks -/

private theorem lock_ext {B : Type} {L : Chain.Lock B} {k : String} {b : B} {x : Nat}
    (h1 : L.kind = k) (h2 : L.block = b) (h3 : L.last = x) : (⟨k, b, x⟩ : Chain.Lock B) = L := by
  subst h1 h2 h3
  rfl

/-- `g` moves each block of the frame back to the highest one that can stay. -/
structure MovesTo (Φ : TFrame E S hn) (stays : TBlock E S hn → Prop)
    (g : TBlock E S hn → TBlock E S hn) : Prop where
  down : ∀ A ∈ Φ.tree, ∀ B ∈ Φ.tree, Φ.Anc A B → stays B → stays A
  back : ∀ B ∈ Φ.tree, Φ.Anc (g B) B ∧ stays (g B)
  highest : ∀ B ∈ Φ.tree, ∀ A ∈ Φ.tree, Φ.Anc A B → stays A → Φ.Anc A (g B)

/-- **Locks stay the same when both sides move them back to the same blocks**, and drop those that
have expired. -/
theorem SameLocks.moved (h : SameLocks c Y η n T m) (hs : Sees S rho hn n.fg.toFrame m.known)
    {stays : TBlock E S hn → Prop} {g : TBlock E S hn → TBlock E S hn}
    (hg : MovesTo n.fg.toFrame stays g)
    {mv : Chain.Lock (Name S rho hn) → Chain.Lock (Name S rho hn)}
    (hk : m'.known = m.known)
    (hm : ∀ i L', (i, L') ∈ Node.LockState.locks m'.locks ↔
      ∃ L, (i, L) ∈ Node.LockState.locks m.locks ∧ (T - 1) / 4 ≤ L.last ∧ L' = mv L)
    (ht : ∀ l', l' ∈ n'.ac.locks ↔ ∃ l ∈ n.ac.locks, ∃ B ∈ n.fg.toFrame.tree, B.root = l.block ∧
      (T - 1) / 4 ≤ l.expiry ∧ l' = { l with block := (g B).root })
    (last : ∀ L, (mv L).last = L.last)
    (above : ∀ L, m.known.root ≤ L.block → (mv L).kind = L.kind ∧
      ∀ B ∈ n.fg.toFrame.tree, L.block = ⟨B.root⟩ → (mv L).block = ⟨(g B).root⟩)
    (other : ∀ L, ¬ m.known.root ≤ L.block →
      (mv L).kind = "passed" ∧ (mv L).block < m.known.root)
    (results : ∀ i, (T - 2) / 4 ≤ i + S.k →
      Node.LockState.results m'.locks i = (n'.ac.saved i).map Name.mk) :
    SameLocks c Y η n' T m' := by
  have tree {a : Name S rho hn} (ha : a ∈ m.known.chains) (hr : m.known.root ≤ a) :
      ∃ B ∈ n.fg.toFrame.tree, a = ⟨B.root⟩ := by
    obtain ⟨B, hB, e⟩ := (hs.chains a).1 ⟨ha, hr⟩
    exact ⟨B, hB, (Name.ext e).symm⟩
  have hgt {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) : g B ∈ n.fg.toFrame.tree :=
    AC.mem_of_anc (hg.back B hB).1 hB
  have hroot {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) :
      m.known.root ≤ (⟨B.root⟩ : Name S rho hn) := ((hs.chains _).2 ⟨B, hB, rfl⟩).2
  -- a block up to which a lock is moved back can stay, and is up to any other lock above it
  have low {C : Name S rho hn} (hC : m.known.root ≤ C) {A B : TBlock E S hn}
      (hA : A ∈ n.fg.toFrame.tree) (hB : B ∈ n.fg.toFrame.tree) (hCA : C ≤ ⟨(g A).root⟩)
      (hCB : C ≤ ⟨B.root⟩) : C ≤ ⟨(g B).root⟩ := by
    obtain ⟨X, hX, e⟩ := hs.below hB hC hCB
    obtain rfl : (⟨X.root⟩ : Name S rho hn) = C := Name.ext e
    exact (hs.le X hX _ (hgt hB)).2 (hg.highest B hB X hX ((hs.le X hX B hB).1 hCB)
      (hg.down X hX _ (hgt hA) ((hs.le X hX _ (hgt hA)).1 hCA) (hg.back A hA).2))
  have back {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) :
      (⟨(g B).root⟩ : Name S rho hn) ≤ ⟨B.root⟩ := (hs.le _ (hgt hB) B hB).2 (hg.back B hB).1
  refine ⟨fun i L' hr hl hf => ?_, fun i x C hC hr hl => ?_, fun i L' hL' => ?_, results⟩
  · rw [hk] at hr
    rw [hm, ht]
    constructor
    · rintro ⟨L, hL, hx, rfl⟩
      by_cases hr' : m.known.root ≤ L.block
      swap
      · exact absurd ((other L hr').1.symm.trans hf) (by decide)
      obtain ⟨hk', hb⟩ := above L hr'
      obtain ⟨B, hB, e⟩ := tree (h.passed i L hL).2 hr'
      refine ⟨_, (h.fast i L hr' hx (hk'.symm.trans hf)).1 hL, B, hB,
        (congrArg Name.root e).symm, hx, ?_⟩
      rw [hb B hB e, last]
    · rintro ⟨⟨b, i', f, x⟩, hl', B, hB, e, hx, e'⟩
      obtain rfl : B.root = b := e
      obtain ⟨k, ⟨b'⟩, x'⟩ := L'
      obtain rfl : k = "fast" := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := AC.Lock.mk.inj e'
      obtain ⟨h1, h2⟩ := above ⟨"fast", ⟨B.root⟩, x'⟩ (hroot hB)
      exact ⟨_, (h.fast i ⟨"fast", ⟨B.root⟩, x'⟩ (hroot hB) hx rfl).2 hl', hx,
        lock_ext h1 (h2 B hB rfl) (last _)⟩
  · rw [hk] at hr
    constructor
    · rintro ⟨L', hL', hf, rfl, hCL⟩
      obtain ⟨L, hL, hx, rfl⟩ := (hm i L').1 hL'
      by_cases hr' : m.known.root ≤ L.block
      swap
      · exact absurd ((other L hr').1.symm.trans hf) (by decide)
      obtain ⟨hk', hb⟩ := above L hr'
      obtain ⟨A, hA, e⟩ := tree (h.passed i L hL).2 hr'
      rw [hb A hA e] at hCL
      obtain ⟨D, hCD, hD⟩ := (h.slow i L.last C hC hr hx).1
        ⟨L, hL, hk'.symm.trans hf, rfl, e ▸ hCL.trans (back hA)⟩
      obtain ⟨B, hB, e'⟩ := h.in_tree hs hD hx (hr.trans hCD)
      obtain rfl : (⟨B.root⟩ : Name S rho hn) = D := Name.ext e'
      refine ⟨⟨(g B).root⟩, low hr hA hB hCL hCD, (ht _).2 ⟨_, hD, B, hB, rfl, hx, ?_⟩⟩
      rw [last]
    · rintro ⟨D, hCD, hD⟩
      obtain ⟨⟨b, i', f, x'⟩, hl', B, hB, e, hx, e'⟩ := (ht _).1 hD
      obtain rfl : B.root = b := e
      obtain ⟨d⟩ := D
      obtain ⟨rfl, rfl, rfl, rfl⟩ := AC.Lock.mk.inj e'
      have hCB := hCD.trans (back hB)
      obtain ⟨L, hL, hf, rfl, hCL⟩ := (h.slow i x C hC hr hx).2 ⟨⟨B.root⟩, hCB, hl'⟩
      obtain ⟨hk', hb⟩ := above L (hr.trans hCL)
      obtain ⟨A, hA, e⟩ := tree (h.passed i L hL).2 (hr.trans hCL)
      refine ⟨mv L, (hm _ _).2 ⟨L, hL, hx, rfl⟩, hk'.trans hf, last L, ?_⟩
      rw [hb A hA e]
      exact low hr hB hA hCD (e ▸ hCL)
  · rw [hk]
    obtain ⟨L, hL, -, rfl⟩ := (hm i L').1 hL'
    have hp := h.passed i L hL
    by_cases hr' : m.known.root ≤ L.block
    · obtain ⟨hk', hb⟩ := above L hr'
      obtain ⟨A, hA, e⟩ := tree hp.2 hr'
      refine ⟨?_, ?_⟩
      · rw [hk']
        exact hp.1.imp_right fun h => h.imp_right fun h => absurd hr' h.not_ge
      · rw [hb A hA e]
        exact ((hs.chains _).2 ⟨_, hgt hA, rfl⟩).1
    · have ho := other L hr'
      exact ⟨.inr (.inr ho.2), hs.down _ ((hs.chains _).2
        ⟨_, hs.ok.rooted.1, congrArg Name.root hs.root.symm⟩).1 _ ho.2.le⟩

/-! ## Today's locks -/

/-- **What is known of today's locks**: they were written after slots before `j` and end within `k`
slots, each lies at or below the result of its slot, if this is still saved, and all lie on one
chain. -/
structure LocksIn (rho : Run (compiled (goldilocks S)) E) [Ordered S rho hn] (j : Nat)
    (A : AC.ACState (par E S hn).n) : Prop where
  slot : ∀ l ∈ A.locks, l.slot < j
  expiry : ∀ l ∈ A.locks, l.expiry ≤ l.slot + S.k
  below : ∀ l ∈ A.locks, ∀ R, A.saved l.slot = some R → (⟨l.block⟩ : Name S rho hn) ≤ ⟨R⟩
  chain : ∀ l ∈ A.locks, ∀ l' ∈ A.locks, OneChain (⟨l.block⟩ : Name S rho hn) ⟨l'.block⟩

section Today

variable {Φ : TFrame E S hn} {K : Known (Name S rho hn)} {j s : Nat}
  {stays : TBlock E S hn → Prop} {g : TBlock E S hn → TBlock E S hn}

theorem Sees.oneChain (hs : Sees S rho hn Φ K) {A B : TBlock E S hn} (hA : A ∈ Φ.tree)
    (hB : B ∈ Φ.tree) :
    OneChain (⟨A.root⟩ : Name S rho hn) ⟨B.root⟩ ↔ Goldilocks.Compatible Φ.tree A B :=
  or_congr (hs.le A hA B hB) (hs.le B hB A hA)

/-- What moves back from one chain stays on one chain. -/
theorem MovesTo.compatible (hg : MovesTo Φ stays g) (hs : Sees S rho hn Φ K)
    {A B : TBlock E S hn} (hA : A ∈ Φ.tree) (hB : B ∈ Φ.tree)
    (h : OneChain (⟨A.root⟩ : Name S rho hn) ⟨B.root⟩) :
    Goldilocks.Compatible Φ.tree (g A) (g B) := by
  rcases (hs.oneChain hA hB).1 h with h | h
  · exact Goldilocks.Anc.total hs.ok.coherent ((hg.back A hA).1.trans h) (hg.back B hB).1
  · exact Goldilocks.Anc.total hs.ok.coherent (hg.back A hA).1 ((hg.back B hB).1.trans h)

theorem LocksIn.moved {A A' : AC.ACState (par E S hn).n} (h : LocksIn rho j A)
    (hs : Sees S rho hn Φ K) (hg : MovesTo Φ stays g) (hA : A'.saved = A.saved)
    (hl : ∀ l' ∈ A'.locks, ∃ l ∈ A.locks, ∃ B ∈ Φ.tree, B.root = l.block ∧
      l' = { l with block := (g B).root }) : LocksIn rho j A' := by
  have hgt {B : TBlock E S hn} (hB : B ∈ Φ.tree) : g B ∈ Φ.tree := AC.mem_of_anc (hg.back B hB).1 hB
  refine ⟨fun l' hl' => ?_, fun l' hl' => ?_, fun l' hl' R hR => ?_, fun l₁ hl₁ l₂ hl₂ => ?_⟩
  · obtain ⟨l, hl, -, -, -, rfl⟩ := hl l' hl'
    exact h.slot l hl
  · obtain ⟨l, hl, -, -, -, rfl⟩ := hl l' hl'
    exact h.expiry l hl
  · obtain ⟨l, hl, B, hB, e, rfl⟩ := hl l' hl'
    refine le_trans ?_ (h.below l hl R (hA ▸ hR))
    rw [← e]
    exact (hs.le _ (hgt hB) B hB).2 (hg.back B hB).1
  · obtain ⟨l₁, h₁, B₁, hB₁, e₁, rfl⟩ := hl l₁ hl₁
    obtain ⟨l₂, h₂, B₂, hB₂, e₂, rfl⟩ := hl l₂ hl₂
    have := h.chain l₁ h₁ l₂ h₂
    rw [← e₁, ← e₂] at this
    exact (hs.oneChain (hgt hB₁) (hgt hB₂)).2 (hg.compatible hs hB₁ hB₂ this)

/-- Today moves live locks back to blocks of the viable tree, or up to the root. -/
theorem movesTo_viable (hs : Sees S rho hn Φ K) :
    MovesTo Φ Φ.AncestorCandidate Φ.viableAncestor where
  down _ _ _ _ hAB h := Frame.ancestorCandidate_of_anc hs.ok hAB h
  back B hB := by
    obtain ⟨h1, h2, -⟩ := Frame.isViableAncestor_iff.1 (AC.viableAncestor_spec hs.ok hB)
    exact ⟨h1, h2⟩
  highest B hB A _ hAB h :=
    (Frame.isViableAncestor_iff.1 (AC.viableAncestor_spec hs.ok hB)).2.2 A hAB h

theorem LocksIn.live {A : AC.ACState (par E S hn).n} (h : LocksIn rho j A)
    (hs : Sees S rho hn Φ K) (t : Time) :
    ∀ B ∈ AC.liveLockBlocks (par E S hn) A.locks Φ t,
      ∀ C ∈ AC.liveLockBlocks (par E S hn) A.locks Φ t, Goldilocks.Compatible Φ.tree B C := by
  have hg := movesTo_viable hs
  have key {B : TBlock E S hn} (hB : B ∈ AC.liveLockBlocks (par E S hn) A.locks Φ t) :
      ∃ l ∈ A.locks, ∃ X ∈ Φ.tree, X.root = l.block ∧ B = Φ.viableAncestor X := by
    obtain ⟨hBt, _, ⟨l, hl, X, hX, e, -, rfl⟩, e'⟩ := hB
    exact ⟨l, hl, X, hX, e, hs.ok.coherent.1 hBt (AC.mem_of_anc (hg.back X hX).1 hX) e'.symm⟩
  intro B hB C hC
  obtain ⟨l, hl, X, hX, e, rfl⟩ := key hB
  obtain ⟨l', hl', X', hX', e', rfl⟩ := key hC
  have := h.chain l hl l' hl'
  rw [← e, ← e'] at this
  exact hg.compatible hs hX hX' this

/-- Few of the committee oppose the block. -/
@[expose] def Few (Φ : TFrame E S hn) (W : AC.View (par E S hn).n) (s : Nat) (B : TBlock E S hn) :
    Prop := 2 * (AC.opponents (par E S hn) Φ W s B).ncard < (par E S hn).committeeSize

theorem Few.down (hs : Sees S rho hn Φ K) {W : AC.View (par E S hn).n} {A B : TBlock E S hn}
    (hAB : Φ.Anc A B) (h : Few Φ W s B) : Few Φ W s A := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ (Set.toFinite _))) h
  rintro i (hi | ⟨x, hx, hi, hxs, H, hH, e, hn'⟩)
  · exact .inl hi
  · refine .inr ⟨x, hx, hi, hxs, H, hH, e, fun hc => hn' ?_⟩
    rcases hc with hc | hc
    · exact Goldilocks.Anc.total hs.ok.coherent hc hAB
    · exact .inr (hAB.trans hc)

/-- Before a vote today moves them further back, up to the highest block that few oppose. -/
theorem movesTo_few (hs : Sees S rho hn Φ K) (W : AC.View (par E S hn).n) (s : Nat) :
    MovesTo Φ (fun A => Φ.AncestorCandidate A ∧ (A = Φ.F ∨ Few Φ W s A))
      (fun B => AC.unlockTarget (par E S hn) Φ W s (Φ.viableAncestor B)) := by
  have hv := movesTo_viable hs
  have hF := hs.ok.rooted
  refine ⟨fun A hA B _ hAB ⟨h1, h2⟩ => ⟨hv.down A hA B ‹_› hAB h1, ?_⟩, fun B hB => ?_,
    fun B hB A hA hAB ⟨h1, h2⟩ => ?_⟩
  · refine h2.imp (fun h => ?_) (Few.down hs hAB)
    subst h
    exact hAB.antisymm hs.ok.coherent (hF.2 A hA)
  · obtain ⟨h1, h2⟩ := hv.back B hB
    unfold AC.unlockTarget
    cases hd : AC.deepest Φ _ with
    | none => exact ⟨hF.2 B hB, .inl .refl, .inl rfl⟩
    | some D =>
      obtain ⟨hD, hDB, hf⟩ := (AC.deepest_mem hd).1
      exact ⟨hDB.trans h1, hv.down D hD _ (AC.mem_of_anc h1 hB) hDB h2, .inr hf⟩
  · have hAv := hv.highest B hB A hA hAB h1
    rcases h2 with rfl | h2
    · unfold AC.unlockTarget
      cases hd : AC.deepest Φ _ with
      | none => exact .refl
      | some D => exact hF.2 D (AC.deepest_mem hd).1.1
    · exact AC.anc_unlockTarget_of_few hs.ok hA hAv h2

end Today

/-! ## Moving locks here -/

section Here

variable {Φ : TFrame E S hn} {K : Known (Name S rho hn)} {s : Nat}
  {stays : TBlock E S hn → Prop} {g : TBlock E S hn → TBlock E S hn}

theorem highestUpTo_is {B : Type} [PartialOrder B] [OrderBot B] {p : B → Prop} {X Z : B}
    (h : Z ≤ X) (h' : p Z) (hmax : ∀ C ≤ X, p C → C ≤ Z) : highestUpTo p X = Z := by
  have hex : ∃ C, IsGreatest {C | C ≤ X ∧ p C} C := ⟨Z, ⟨h, h'⟩, fun C hC => hmax C hC.1 hC.2⟩
  unfold highestUpTo
  rw [dite_eq_left hex]
  exact hex.choose_spec.unique ⟨⟨h, h'⟩, fun C hC => hmax C hC.1 hC.2⟩

/-- **A lock inside the limits** moves to the same block as today's, if it would go up to a block
below which are those that can stay. -/
theorem pull_block (hs : Sees S rho hn Φ K) (hg : MovesTo Φ stays g)
    (hc : ∀ A ∈ Φ.tree, stays A → Φ.AncestorCandidate A)
    {L L' : Chain.Lock (Name S rho hn)} {B : TBlock E S hn} (hB : B ∈ Φ.tree)
    (e : L.block = ⟨B.root⟩) (hL : ∀ A ∈ Φ.viableTree Φ.tree, Φ.Anc A B →
      (stays A ↔ A = Φ.F ∨ (⟨A.root⟩ : Name S rho hn) ≤ L'.block)) :
    ((K.limits (text S rho hn).record).pull L L').block = ⟨(g B).root⟩ := by
  obtain ⟨h1, h2⟩ := hg.back B hB
  have hgt := AC.mem_of_anc h1 hB
  have hl := limits_same hs
  refine highestUpTo_is (e ▸ (hs.le _ hgt B hB).2 h1) ?_ fun C hCB hC => ?_
  · have hroot : Φ.Anc (g B) Φ.F → (⟨(g B).root⟩ : Name S rho hn) ≤ K.root := fun h =>
      hs.root ▸ (hs.le _ hgt _ hs.ok.rooted.1).2 h
    rcases hc _ hgt h2 with h | h
    · exact .inr (hroot h)
    · rcases (hL _ h h1).1 h2 with h' | h'
      · exact .inr (hroot (h' ▸ .refl))
      · exact .inl ⟨(hl.cross _).2 ⟨_, h, rfl⟩, h'⟩
  · rcases hC with ⟨hx, hC⟩ | hC
    · obtain ⟨A, hA, e'⟩ := (hl.cross C).1 hx
      obtain rfl : (⟨A.root⟩ : Name S rho hn) = C := Name.ext e'
      have hAB := (hs.le A hA.1 B hB).1 (e ▸ hCB)
      exact (hs.le A hA.1 _ hgt).2 (hg.highest B hB A hA.1 hAB ((hL A hA hAB).2 (.inr hC)))
    · have h : K.root ≤ (⟨(g B).root⟩ : Name S rho hn) :=
        hs.root ▸ (hs.le _ hs.ok.rooted.1 _ hgt).2 (hs.ok.rooted.2 _ hgt)
      exact hC.trans h

/-- A lock that the root has passed goes below the root. -/
theorem pull_passed (l : Limits (Name S rho hn)) {L L' : Chain.Lock (Name S rho hn)}
    (h : ¬ l.root ≤ L.block) : (l.pull L L').kind = "passed" ∧ (l.pull L L').block < l.root := by
  refine ⟨ite_eq_right h, ?_⟩
  change highestUpTo _ _ < _
  unfold highestUpTo
  split_ifs with hex
  · obtain ⟨⟨h1, h2⟩, -⟩ := hex.choose_spec
    refine lt_of_le_of_ne (h2.elim (fun h2 => absurd (h2.1.1.trans h1) h) id) fun e => h (e ▸ h1)
  · exact lt_of_le_of_ne bot_le fun e => h (e ▸ bot_le)

/-- **Few oppose the same blocks**, if all votes are of the committee. -/
theorem tolerated_iff (hs : Sees S rho hn Φ K) {L : Look V (Name S rho hn)}
    {W : AC.View (par E S hn).n} (hv : SameView s L W) {C : Finset V}
    (hC : (par E S hn).committeeSize = C.card)
    (hm : ∀ x X, (x, X) ∈ L.all ∨ (x, X) ∈ L.resolved → x ∈ C) {B : TBlock E S hn}
    (hB : B ∈ Φ.tree) (hr : Resolved Φ W) :
    Tolerated (fun _ A => A.ncard) (fun _ => ↑C) s L (⟨B.root⟩ : Name S rho hn) ↔ Few Φ W s B := by
  have key : rho.ownKey '' (Chain.opponents L (⟨B.root⟩ : Name S rho hn) ∩ ↑C) =
      AC.opponents (par E S hn) Φ W s B := by
    ext i
    constructor
    · rintro ⟨x, ⟨⟨X, hX, hc⟩ | hx, -⟩, rfl⟩
      · have hX := (hv.resolved x X).1 hX
        obtain ⟨H, hH, e⟩ := hr _ hX
        obtain rfl : (⟨H.root⟩ : Name S rho hn) = X := Name.ext e
        exact .inr ⟨_, hX, rfl, rfl, H, hH, rfl, fun h => hc ((hs.oneChain hH hB).2 h)⟩
      · exact .inl ((hv.twice x).1 hx)
    · rintro (hi | ⟨y, hy, rfl, -, H, hH, e, hc⟩)
      · have e : rho.ownKey (rho.key i) = i := rho.key.symm_apply_apply i
        have hx := (hv.twice (rho.key i)).2 (e.symm ▸ hi)
        obtain ⟨X, -, hX, -⟩ := id hx
        exact ⟨rho.key i, ⟨.inr hx, hm _ X (.inl hX)⟩, e⟩
      · have e' : rho.ownKey (rho.key y.val) = y.val := rho.key.symm_apply_apply _
        have hX : (rho.key y.val, (⟨H.root⟩ : Name S rho hn)) ∈ L.resolved := by
          rw [hv.resolved, e', ← hv.slot.2 y hy, e]
          exact hy
        exact ⟨_, ⟨.inl ⟨_, hX, fun h => hc ((hs.oneChain hH hB).1 h)⟩, hm _ _ (.inr hX)⟩, e'⟩
  change 2 * (Chain.opponents L _ ∩ ↑C : Set V).ncard < (↑C : Set V).ncard ↔ _
  rw [Few, ← key, ncard_keys, hC, Set.ncard_coe_finset]

end Here

/-! ## The vote -/

section Settle

variable {s : Nat} {L : Look V (Name S rho hn)} {W : AC.View (par E S hn).n}

omit [Ordered S rho hn] [DecidableEq V] in
/-- What `unlock` keeps when all locks are of earlier slots. -/
theorem mem_unlock {Φ : TFrame E S hn} (hΦ : FrameOK Φ) {A : Set AC.Lock}
    (hA : ∀ l ∈ A, l.slot < s) (l' : AC.Lock) :
    l' ∈ AC.unlock (par E S hn) A Φ t s W ↔ ∃ l ∈ A, ∃ B ∈ Φ.tree, B.root = l.block ∧
      (par E S hn).slot t ≤ l.expiry ∧ l' = { l with
        block := (AC.unlockTarget (par E S hn) Φ W s (Φ.viableAncestor B)).root } := by
  constructor
  · rintro ⟨_, ⟨l, hl, B, hB, e, he, rfl⟩, X, hX, e', rfl⟩
    refine ⟨l, hl, B, hB, e, he, ?_⟩
    have hAn := (Frame.isViableAncestor_iff.1 (AC.viableAncestor_spec hΦ hB)).1
    rw [ite_eq_left (Int.ofNat_lt.2 (hA l hl)), hΦ.coherent.1 hX (AC.mem_of_anc hAn hB) e']
  · rintro ⟨l, hl, B, hB, e, he, rfl⟩
    have hAn := (Frame.isViableAncestor_iff.1 (AC.viableAncestor_spec hΦ hB)).1
    refine ⟨_, ⟨l, hl, B, hB, e, he, rfl⟩, _, AC.mem_of_anc hAn hB, rfl, ?_⟩
    rw [ite_eq_left (Int.ofNat_lt.2 (hA l hl))]

/-- **Both nodes move their locks to the same blocks** for the vote in slot `s + 1`, or for a
proposal. Then the locks have been moved, as the heads need it (`Settled`). -/
theorem locks_move (hs : Sees S rho hn n.fg.toFrame m.known) (h : SameLocks c Y η n (4 * s + 5) m)
    (hin : LocksIn rho s n.ac) (ht : (par E S hn).slot t = s + 1) (hv : SameView s L W)
    (hr : Resolved n.fg.toFrame W)
    (hC : (par E S hn).committeeSize = ((today S rho c Y η).committee s).card)
    (hm : ∀ x X, (x, X) ∈ L.all ∨ (x, X) ∈ L.resolved → x ∈ (today S rho c Y η).committee s)
    (hk : m'.known = m.known)
    (hl : m'.locks = (protocol S rho hn c Y η).keeper.move m.locks m.limits s L) :
    let n' : NodeState (goldilocksNode (par E S hn)) :=
      { n with ac := { n.ac with locks := AC.unlock (par E S hn) n.ac.locks n.fg.toFrame t s W } }
    SameLocks c Y η n' (4 * s + 5) m' ∧ Settled s n' m' ∧ LocksIn rho s n'.ac := by
  intro n'
  have hg := movesTo_few hs W s
  have hun := mem_unlock (W := W) (t := t) hs.ok hin.slot
  have hTol {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) :=
    tolerated_iff hs hv hC hm hB hr
  -- a lock moves back as far as few oppose it
  have hstay (L₀ : Chain.Lock (Name S rho hn)) (B : TBlock E S hn) (hB : B ∈ n.fg.toFrame.tree)
      (e : L₀.block = ⟨B.root⟩) (A : TBlock E S hn)
      (hA : A ∈ n.fg.toFrame.viableTree n.fg.toFrame.tree) (hAB : n.fg.toFrame.Anc A B) :
      (n.fg.toFrame.AncestorCandidate A ∧ (A = n.fg.toFrame.F ∨ Few n.fg.toFrame W s A) ↔
        A = n.fg.toFrame.F ∨ (⟨A.root⟩ : Name S rho hn) ≤ (givingUp (fun _ A => A.ncard)
          (fun s => ↑((today S rho c Y η).committee s)) s L L₀).block) := by
    have hroot {A : TBlock E S hn} (hA : A ∈ n.fg.toFrame.tree)
        (h : (⟨A.root⟩ : Name S rho hn) ≤ m.known.root) : A = n.fg.toFrame.F :=
      ((hs.le A hA _ hs.ok.rooted.1).1 (hs.root ▸ h)).antisymm hs.ok.coherent
        (hs.ok.rooted.2 A hA)
    refine (and_iff_right (.inr hA)).trans (or_congr_right' fun hAF => ?_)
    have hB' := (hs.chains ⟨B.root⟩).2 ⟨B, hB, rfl⟩
    -- the highest block of the frame that few oppose
    by_cases hex : ∃ X, X ∈ n.fg.toFrame.tree ∧ n.fg.toFrame.Anc X B ∧ Few n.fg.toFrame W s X
    · obtain ⟨D, hD⟩ := AC.exists_deepest hs.ok (S := {X | X ∈ n.fg.toFrame.tree ∧
        n.fg.toFrame.Anc X B ∧ Few n.fg.toFrame W s X}) (fun _ h => h.1) hex
      have hmax := AC.anc_deepest hs.ok (fun _ h => h.1) (fun X hX X' hX' =>
        Goldilocks.Anc.total hs.ok.coherent hX.2.1 hX'.2.1) hD
      obtain ⟨hDt, hDB, hDf⟩ := (AC.deepest_mem hD).1
      have e' : (givingUp (fun _ A => A.ncard) (fun s => ↑((today S rho c Y η).committee s)) s L
          L₀).block = ⟨D.root⟩ := by
        refine highestUpTo_is (e ▸ (hs.le D hDt B hB).2 hDB) ((hTol hDt).2 hDf) fun X hX hXt => ?_
        rw [e] at hX
        rcases hs.total _ hB'.1 _ hB'.2 X hX with h | h
        · obtain ⟨X, hX', rfl⟩ : ∃ A ∈ n.fg.toFrame.tree, X = ⟨A.root⟩ := by
            obtain ⟨A, hA, e⟩ := hs.below hB h hX
            exact ⟨A, hA, (Name.ext e).symm⟩
          exact (hs.le X hX' D hDt).2
            (hmax X ⟨hX', (hs.le X hX' B hB).1 hX, (hTol hX').1 hXt⟩)
        · exact h.trans ((hs.chains _).2 ⟨D, hDt, rfl⟩).2
      rw [e', hs.le A hA.1 D hDt]
      exact ⟨fun h => hmax A ⟨hA.1, hAB, h⟩, fun h => hDf.down hs h⟩
    · refine ⟨fun h => absurd ⟨A, hA.1, hAB, h⟩ hex, fun h => absurd (hroot hA.1 (h.trans ?_)) hAF⟩
      change highestUpTo _ _ ≤ _
      unfold highestUpTo
      split_ifs with hZ
      swap
      · exact bot_le
      obtain ⟨⟨hX, hXt⟩, -⟩ := hZ.choose_spec
      generalize hZ.choose = Z at hX hXt ⊢
      rw [e] at hX
      refine (hs.total _ hB'.1 _ hB'.2 _ hX).resolve_left fun h => ?_
      obtain ⟨A, hA, e'⟩ := hs.below hB h hX
      obtain rfl : (⟨A.root⟩ : Name S rho hn) = Z := Name.ext e'
      exact hex ⟨A, hA, (hs.le A hA B hB).1 hX, (hTol hA).1 hXt⟩
  have hc : ∀ A ∈ n.fg.toFrame.tree, n.fg.toFrame.AncestorCandidate A ∧
      (A = n.fg.toFrame.F ∨ Few n.fg.toFrame W s A) → n.fg.toFrame.AncestorCandidate A :=
    fun _ _ h => h.1
  have hT : (4 * s + 5 - 1) / 4 = s + 1 := by omega
  have hin' : LocksIn rho s n'.ac := hin.moved hs hg rfl fun l' hl' => by
    obtain ⟨l, hl, B, hB, e, -, e'⟩ := (hun l').1 hl'
    exact ⟨l, hl, B, hB, e, e'⟩
  have hmem : ∀ i L', (i, L') ∈ Node.LockState.locks m'.locks ↔
      ∃ L₀, (i, L₀) ∈ Node.LockState.locks m.locks ∧ (4 * s + 5 - 1) / 4 ≤ L₀.last ∧
        L' = m.limits.pull L₀ (givingUp (fun _ A => A.ncard)
          (fun s => ↑((today S rho c Y η).committee s)) s L L₀) := by
    intro i L'
    rw [hl, hT]
    exact Iff.rfl
  have habove (L₀ : Chain.Lock (Name S rho hn)) (hr : m.known.root ≤ L₀.block) :
      (m.limits.pull L₀ (givingUp (fun _ A => A.ncard)
        (fun s => ↑((today S rho c Y η).committee s)) s L L₀)).kind = L₀.kind ∧
      ∀ B ∈ n.fg.toFrame.tree, L₀.block = ⟨B.root⟩ → (m.limits.pull L₀ (givingUp
        (fun _ A => A.ncard) (fun s => ↑((today S rho c Y η).committee s)) s L L₀)).block =
          ⟨(AC.unlockTarget (par E S hn) n.fg.toFrame W s
            (n.fg.toFrame.viableAncestor B)).root⟩ :=
    ⟨ite_eq_left hr, fun B hB e => pull_block hs hg hc hB e (hstay L₀ B hB e)⟩
  refine ⟨h.moved hs hg hk hmem (fun l' => ?_) (fun _ => rfl) habove
    (fun L₀ hr => pull_passed _ hr) (fun i hi => ?_), ⟨fun l' hl' => ?_, fun i L' hL' => ?_,
      fun t => hin'.live hs t⟩, hin'⟩
  · rw [hT, ← ht]
    exact hun l'
  · rw [hl]
    exact h.results i hi
  · obtain ⟨l, hl, B, hB, e, -, rfl⟩ := (hun l').1 hl'
    have := hg.back B hB
    exact ⟨hin.slot l hl, _, AC.mem_of_anc this.1 hB, rfl, this.2.1⟩
  · obtain ⟨L₀, hL₀, -, rfl⟩ := (hmem i L').1 hL'
    rw [hk]
    by_cases hr' : m.known.root ≤ L₀.block
    · obtain ⟨B, hB, e⟩ := (hs.chains _).1 ⟨(h.passed i L₀ hL₀).2, hr'⟩
      rw [(habove L₀ hr').2 B hB (Name.ext e).symm]
      exact .inl ((hs.chains _).2 ⟨_, AC.mem_of_anc (hg.back B hB).1 hB, rfl⟩).2
    · exact .inr (pull_passed _ hr').2.le

end Settle

/-! ## The count -/

section Count

variable {j : Nat}

/-- **What is known of today's saved results**: there are none of negative slots, and the node has
the blocks of all others. -/
structure SavedIn (K : Known (Name S rho hn)) (A : AC.ACState (par E S hn).n) : Prop where
  neg : ∀ i < 0, A.saved i = none
  known : ∀ i R, A.saved i = some R → (⟨R⟩ : Name S rho hn) ∈ K.chains

/-- The locks that a node here holds when it writes new ones: those that are not expired, where they
are now. -/
@[expose] def oldLocks (m : TodayCalls.State (protocol S rho hn c Y η)) (j : Nat) :
    Set (Nat × Chain.Lock (Name S rho hn)) :=
  (fun x => (x.1, m.limits.pull x.2 x.2)) '' {x ∈ Node.LockState.locks m.locks | j < x.2.last}

variable (hs : Sees S rho hn n.fg.toFrame m.known) (h : SameLocks c Y η n (4 * j + 6) m)
  (hin : LocksIn rho j n.ac) (ht : (par E S hn).slot t = j + 1)

include hs in
/-- **When it counts, a node here trims its locks** to where today's live locks are. -/
theorem SameLocks.trim (h : SameLocks c Y η n (4 * j + 6) m) (ht : (par E S hn).slot t = j + 1)
    (hk : m'.known = m.known)
    (hf : n'.ac.locks = AC.liveLocks (par E S hn) n.ac.locks n.fg.toFrame t)
    (hl : Node.LockState.locks m'.locks = oldLocks m j)
    (results : ∀ i, (4 * j + 6 - 2) / 4 ≤ i + S.k →
      Node.LockState.results m'.locks i = (n'.ac.saved i).map Name.mk) :
    SameLocks c Y η n' (4 * j + 6) m' ∧ ∀ i L, (i, L) ∈ oldLocks m j →
      OneChain m.known.root L.block ∧
        (L.kind = "fast" ∨ L.kind = "slow" → m.known.root ≤ L.block) := by
  have hg := movesTo_viable hs
  have hT : (4 * j + 6 - 1) / 4 = j + 1 := by omega
  have habove (L₀ : Chain.Lock (Name S rho hn)) (hr : m.known.root ≤ L₀.block) :
      (m.limits.pull L₀ L₀).kind = L₀.kind ∧ ∀ B ∈ n.fg.toFrame.tree, L₀.block = ⟨B.root⟩ →
        (m.limits.pull L₀ L₀).block = ⟨(n.fg.toFrame.viableAncestor B).root⟩ :=
    ⟨ite_eq_left hr, fun B hB e => pull_block hs hg (fun _ _ h => h) hB e fun A hA hAB =>
        iff_of_true (.inr hA) (.inr (e ▸ (hs.le A hA.1 B hB).2 hAB))⟩
  refine ⟨h.moved hs hg (mv := fun L => m.limits.pull L L) hk (fun i L' => ?_) (fun l' => ?_)
    (fun _ => rfl) habove (fun L₀ hr => pull_passed _ hr) results, ?_⟩
  · rw [hl, hT]
    constructor
    · rintro ⟨⟨i, L⟩, ⟨hL, hx⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨L, hL, hx, rfl⟩
    · rintro ⟨L, hL, hx, rfl⟩
      exact ⟨(i, L), ⟨hL, hx⟩, rfl⟩
  · rw [hf, hT, ← ht]
    exact Iff.rfl
  · rintro i L ⟨⟨i, L⟩, ⟨hL, hx⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    by_cases hr' : m.known.root ≤ L.block
    · obtain ⟨B, hB, e⟩ := (hs.chains _).1 ⟨(h.passed i L hL).2, hr'⟩
      have : m.known.root ≤ (m.limits.pull L L).block := by
        rw [(habove L hr').2 B hB (Name.ext e).symm]
        exact ((hs.chains _).2 ⟨_, AC.mem_of_anc (hg.back B hB).1 hB, rfl⟩).2
      exact ⟨.inl this, fun _ => this⟩
    · obtain ⟨h1, h2⟩ := pull_passed (L' := L) m.limits hr'
      refine ⟨.inr h2.le, ?_⟩
      change (m.limits.pull L L).kind = _ ∨ _ → _
      rw [h1]
      exact fun h => by rcases h with h | h <;> exact absurd h (by decide)

include hs h hin ht in
/-- **The same blocks conflict with a lock.** Today only the highest lock is asked. -/
theorem conflicts_iff {X : TBlock E S hn} (hX : X ∈ n.fg.toFrame.tree) :
    (∀ M ∈ {L | ∃ i < j, (i, L) ∈ oldLocks m j}, OneChain (⟨X.root⟩ : Name S rho hn) M.block) ↔
      ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t X := by
  obtain ⟨h₂, hr⟩ := h.trim hs (n' := { n with ac := { n.ac with
    locks := AC.liveLocks (par E S hn) n.ac.locks n.fg.toFrame t } })
    (m' := { m with locks := ⟨Node.LockState.results m.locks, oldLocks m j⟩ })
    ht rfl rfl rfl h.results
  have hchain := hin.live hs t
  have hT : (4 * j + 6 - 1) / 4 = j + 1 := by omega
  have hXr := ((hs.chains ⟨X.root⟩).2 ⟨X, hX, rfl⟩).2
  constructor
  · rintro hM ⟨H, hH, hc⟩
    obtain ⟨hHt, l, hl, e⟩ := (AC.deepest_mem hH).1
    obtain ⟨l₀, hl₀, B, hB, -, he, e₀⟩ := id hl
    have hlj : l.slot < j := by rw [e₀]; exact hin.slot l₀ hl₀
    have hle : (4 * j + 6 - 1) / 4 ≤ l.expiry := by rw [hT, ← ht, e₀]; exact he
    have hHr := ((hs.chains ⟨H.root⟩).2 ⟨H, hHt, rfl⟩).2
    obtain ⟨b, i, f, x⟩ := l
    obtain rfl : b = H.root := e
    refine hc ((hs.oneChain hX hHt).1 ?_)
    cases f with
    | true => exact hM _ ⟨i, hlj, (h₂.fast i ⟨"fast", ⟨H.root⟩, x⟩ hHr hle rfl).2 hl⟩
    | false =>
      by_cases hb : (⟨H.root⟩ : Name S rho hn) = ⊥
      · exact .inr (hb ▸ bot_le)
      obtain ⟨L, hL, -, -, hHL⟩ := (h₂.slow i x _ hb hHr hle).2 ⟨⟨H.root⟩, le_rfl, hl⟩
      rcases hM L ⟨i, hlj, hL⟩ with h | h
      · exact hs.total _ (h₂.passed i L hL).2 _ h _ hHL
      · exact .inr (hHL.trans h)
  · rintro hc M ⟨i, hi, hM⟩
    have key {Z : Name S rho hn} (hZ : M.block ≤ Z) {f : Bool}
        (hl : (⟨Z.root, i, f, M.last⟩ : AC.Lock) ∈
          AC.liveLocks (par E S hn) n.ac.locks n.fg.toFrame t) :
        OneChain (⟨X.root⟩ : Name S rho hn) M.block := by
      obtain ⟨l₀, hl₀, B, hB, e, he, e₀⟩ := id hl
      have hBt := AC.mem_of_anc ((movesTo_viable hs).back B hB).1 hB
      obtain rfl : Z = ⟨(n.fg.toFrame.viableAncestor B).root⟩ :=
        Name.ext (congrArg AC.Lock.block e₀)
      have hmem : n.fg.toFrame.viableAncestor B ∈
          AC.liveLockBlocks (par E S hn) n.ac.locks n.fg.toFrame t := ⟨hBt, _, hl, rfl⟩
      obtain ⟨H, hH⟩ := AC.exists_deepest hs.ok (fun _ h => h.1) ⟨_, hmem⟩
      have hHt := (AC.deepest_mem hH).1.1
      have hBH := AC.anc_deepest hs.ok (fun _ h => h.1) hchain hH _ hmem
      have hMH := hZ.trans ((hs.le _ hBt H hHt).2 hBH)
      have : OneChain (⟨X.root⟩ : Name S rho hn) ⟨H.root⟩ :=
        (hs.oneChain hX hHt).2 (by_contra fun h => hc ⟨H, hH, h⟩)
      rcases this with h | h
      · exact hs.total _ ((hs.chains _).2 ⟨H, hHt, rfl⟩).1 _ h _ hMH
      · exact .inr (hMH.trans h)
    have hMl : (4 * j + 6 - 1) / 4 ≤ M.last := by
      obtain ⟨⟨_, L⟩, ⟨-, hx⟩, e⟩ := id hM
      obtain ⟨-, rfl⟩ := Prod.mk.inj e
      rw [hT]
      exact hx
    rcases (h₂.passed i M hM).1 with hk | hk | hk
    · exact key le_rfl ((h₂.fast i M ((hr i M hM).2 (.inl hk)) hMl hk).1 hM)
    · by_cases hb : M.block = ⊥
      · exact .inr (hb ▸ bot_le)
      obtain ⟨D, hMD, hD⟩ := (h₂.slow i M.last M.block hb ((hr i M hM).2 (.inr hk)) hMl).1
        ⟨M, hM, hk, rfl, le_rfl⟩
      exact key hMD hD
    · exact .inr (hk.le.trans hXr)

include hs h ht in
/-- **A new fast lock gets the same expiry.** -/
theorem expiry_eq : addsUp S.k S.c j {L | ∃ i < j, (i, L) ∈ oldLocks m j} =
    AC.fastExpiry (par E S hn) n.ac.locks n.fg.toFrame t j := by
  obtain ⟨h₂, hr⟩ := h.trim hs (n' := { n with ac := { n.ac with
    locks := AC.liveLocks (par E S hn) n.ac.locks n.fg.toFrame t } })
    (m' := { m with locks := ⟨Node.LockState.results m.locks, oldLocks m j⟩ })
    ht rfl rfl rfl h.results
  have hT : (4 * j + 6 - 1) / 4 = j + 1 := by omega
  have key : {e | ∃ L ∈ {L | ∃ i < j, (i, L) ∈ oldLocks m j}, L.kind = "fast" ∧ e = L.last} =
      {e | ∃ l ∈ AC.liveLocks (par E S hn) n.ac.locks n.fg.toFrame t, l.fast = true ∧
        l.slot < j ∧ e = l.expiry} := by
    ext e
    constructor
    · rintro ⟨M, ⟨i, hi, hM⟩, hk, rfl⟩
      have hMl : (4 * j + 6 - 1) / 4 ≤ M.last := by
        obtain ⟨⟨_, L⟩, ⟨-, hx⟩, e⟩ := id hM
        obtain ⟨-, rfl⟩ := Prod.mk.inj e
        rw [hT]
        exact hx
      exact ⟨_, (h₂.fast i M ((hr i M hM).2 (.inl hk)) hMl hk).1 hM, rfl, hi, rfl⟩
    · rintro ⟨l, hl, hf, hi, rfl⟩
      obtain ⟨l₀, hl₀, B, hB, e, he, e₀⟩ := id hl
      have hBt := AC.mem_of_anc ((movesTo_viable hs).back B hB).1 hB
      obtain ⟨b, i, f, x⟩ := l
      obtain ⟨rfl, rfl, rfl, rfl⟩ := AC.Lock.mk.inj e₀
      exact ⟨⟨"fast", _, _⟩, ⟨_, hi, (h₂.fast _ ⟨"fast", ⟨_⟩, _⟩
        ((hs.chains _).2 ⟨_, hBt, rfl⟩).2 (by rw [hT, ← ht]; exact he) rfl).2
          (by dsimp only at hf; rw [← hf]; exact hl)⟩, rfl, rfl⟩
  unfold addsUp AC.fastExpiry
  dsimp only
  rw [key]
  split_ifs <;> rfl

/-- The blocks on which today's node can write a slow lock for a result `C`: the `k` results up to
this one are above them. -/
abbrev Slow (A : AC.ACState (par E S hn).n) (Φ : TFrame E S hn) (j : Nat) (B : TBlock E S hn) :
    Prop := ∀ i : Int, (j : Int) - S.k < i → i < j →
      ∃ X ∈ Φ.tree, A.saved i = some X.root ∧ Φ.Anc B X

include hs h in
/-- **The same blocks lie below all results of the last `k` slots.** -/
theorem rests_iff (hsv : SavedIn m.known n.ac) (h2 : 2 ≤ S.k) {C B : TBlock E S hn}
    (hC : C ∈ n.fg.toFrame.tree) (hB : B ∈ n.fg.toFrame.tree)
    {note : Note V (Name S rho hn)} (hn' : note.result = some ⟨C.root⟩) :
    (Node.LockState.past m.locks j note).Rests S.k ⟨B.root⟩ ↔
      Slow n.ac n.fg.toFrame j B ∧ n.fg.toFrame.Anc B C := by
  have hBr := ((hs.chains ⟨B.root⟩).2 ⟨B, hB, rfl⟩).2
  have hres : ∀ i, j < i + S.k → i ≠ j → ∀ hi : i ≤ j,
      (Node.LockState.past m.locks j note i hi).result = (n.ac.saved i).map Name.mk := by
    intro i hi hij hle
    rw [← h.results i (by omega)]
    exact congrArg Note.result (ite_eq_right hij)
  have hself : ∀ hi : j ≤ j, (Node.LockState.past m.locks j note j hi).result = some ⟨C.root⟩ :=
    fun _ => (congrArg Note.result (ite_eq_left rfl)).trans hn'
  constructor
  · rintro ⟨hk, hR⟩
    refine ⟨fun i h1 h2 => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
      obtain ⟨R, hR, hBR⟩ := hR i (by omega) (by omega)
      rw [hres i (by omega) (by omega)] at hR
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hR
      obtain ⟨X, hX, e⟩ := (hs.chains ⟨r⟩).1 ⟨hsv.known _ r hr, hBr.trans hBR⟩
      obtain rfl : X.root = r := e
      exact ⟨X, hX, hr, (hs.le B hB X hX).1 hBR⟩
    · obtain ⟨R, hR, hBR⟩ := hR j le_rfl (by omega)
      rw [hself] at hR
      cases hR
      exact (hs.le B hB C hC).1 hBR
  · rintro ⟨hsl, hBC⟩
    refine ⟨?_, fun i hi hlt => ?_⟩
    · by_contra hk
      obtain ⟨X, -, hX, -⟩ := hsl (-1) (by omega) (by omega)
      rw [hsv.neg _ (by omega)] at hX
      cases hX
    · by_cases hij : i = j
      · subst hij
        exact ⟨_, hself _, (hs.le B hB C hC).2 hBC⟩
      · obtain ⟨X, hX, hs', hBX⟩ := hsl i (by omega) (by omega)
        rw [hres i hlt hij, hs']
        exact ⟨_, rfl, (hs.le B hB X hX).2 hBX⟩

include hs hin ht in
/-- What lies below all results of the last `k` slots conflicts with no live lock: each was written
in one of these slots, at or below its result. -/
theorem slow_free {B : TBlock E S hn} (hB : Slow n.ac n.fg.toFrame j B) :
    ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t B := by
  rintro ⟨H, hH, hc⟩
  obtain ⟨hHt, _, ⟨l, hl, X, hX, e, he, rfl⟩, e'⟩ := (AC.deepest_mem hH).1
  have h1 := hin.slot l hl
  have h2 := hin.expiry l hl
  have h3 : j + 1 ≤ l.expiry := ht.symm.trans_le he
  obtain ⟨Z, hZ, hz, hBZ⟩ := hB l.slot (by omega) (by omega)
  have hXZ := (hs.le X hX Z hZ).1 (by rw [e]; exact hin.below l hl _ hz)
  have hv := ((movesTo_viable hs).back X hX).1
  obtain rfl := hs.ok.coherent.1 (AC.mem_of_anc hv hX) hHt e'
  exact hc (Goldilocks.Anc.total hs.ok.coherent hBZ (hv.trans hXZ))

/-- The blocks on which today's node can write a lock for a result `C`. -/
abbrev Path (n : NodeState (goldilocksNode (par E S hn))) (t : Time) (C : TBlock E S hn) :
    Set (TBlock E S hn) := {B | B ∈ AC.confirmationPath (par E S hn) n.fg.toFrame C ∧
      ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t B}

/-- What a node here writes down for a result. -/
abbrev noteOf (m : TodayCalls.State (protocol S rho hn c Y η)) (j : Nat) (C : TBlock E S hn) :
    Note V (Name S rho hn) := ⟨(countLook m j).resolved, (countLook m j).all, some ⟨C.root⟩⟩

omit [Ordered S rho hn] [DecidableEq V] in
private theorem chain_path (hΦ : FrameOK n.fg.toFrame) {C : TBlock E S hn}
    {p : TBlock E S hn → Prop} : ∀ B ∈ {B | B ∈ Path n t C ∧ p B},
      ∀ B' ∈ {B | B ∈ Path n t C ∧ p B}, Goldilocks.Compatible n.fg.toFrame.tree B B' :=
  fun _ h _ h' => Goldilocks.Anc.total hΦ.coherent h.1.1.2.2 h'.1.1.2.2

include hs h hin ht in
/-- **The new slow locks lock the same.** -/
theorem slow_same (hsv : SavedIn m.known n.ac) (h2 : 2 ≤ S.k) {C : TBlock E S hn}
    (hC : C ∈ n.fg.toFrame.tree) (C₀ : Name S rho hn) (hb : C₀ ≠ ⊥) (hr : m.known.root ≤ C₀) :
    (∃ L ∈ slowLocks S.k j (Node.LockState.past m.locks j (noteOf m j C)) ∅, C₀ ≤ L.block) ↔
      ∃ B, AC.deepest n.fg.toFrame {B | B ∈ Path n t C ∧ Slow n.ac n.fg.toFrame j B} = some B ∧
        C₀ ≤ ⟨B.root⟩ := by
  have hself : (Node.LockState.past m.locks j (noteOf m j C) j le_rfl).result = some ⟨C.root⟩ :=
    congrArg Note.result (ite_eq_left rfl)
  constructor
  · rintro ⟨L, ⟨-, ⟨hk, hR⟩, -⟩, hCL⟩
    obtain ⟨R, hR', hL⟩ := hR j le_rfl (by omega)
    rw [hself] at hR'
    cases hR'
    obtain ⟨B, hB, e⟩ := hs.below hC hr (hCL.trans hL)
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = C₀ := Name.ext e
    obtain ⟨h1, h3⟩ := (rests_iff hs h hsv h2 hC hB (note := noteOf m j C) rfl).1
      ⟨hk, fun i hi hlt => (hR i hi hlt).imp fun R h => ⟨h.1, hCL.trans h.2⟩⟩
    have hBS : B ∈ {B | B ∈ Path n t C ∧ Slow n.ac n.fg.toFrame j B} :=
      ⟨⟨⟨hB, fun e => hb (Name.ext e), h3⟩, slow_free hs hin ht h1⟩, h1⟩
    obtain ⟨D, hD⟩ := AC.exists_deepest hs.ok (fun _ h => h.1.1.1) ⟨B, hBS⟩
    exact ⟨D, hD, (hs.le B hB D (AC.deepest_mem hD).1.1.1.1).2
      (AC.anc_deepest hs.ok (fun _ h => h.1.1.1) (chain_path hs.ok) hD B hBS)⟩
  · rintro ⟨B, hB, hCB⟩
    obtain ⟨⟨⟨hBt, -, hBC⟩, -⟩, hBs⟩ := (AC.deepest_mem hB).1
    exact ⟨⟨"slow", ⟨B.root⟩, j + S.k⟩, ⟨rfl,
      (rests_iff hs h hsv h2 hC hBt (note := noteOf m j C) rfl).2 ⟨hBs, hBC⟩, rfl⟩, hCB⟩

include hs h hin ht in
/-- **The new fast lock is the same.** -/
theorem fast_same (hv : SameView j (countLook m j) (countView n.ac n.fg.toFrame j))
    (hcom : (par E S hn).committeeSize = ((today S rho c Y η).committee j).card)
    {C : TBlock E S hn} (hC : C ∈ n.fg.toFrame.tree) (L : Chain.Lock (Name S rho hn))
    (hr : m.known.root ≤ L.block) :
    L ∈ fastLocks (fun _ A => A.ncard) (fun s => ↑((today S rho c Y η).committee s))
        (addsUp S.k S.c) j (Node.LockState.past m.locks j (noteOf m j C))
          {L | ∃ i < j, (i, L) ∈ oldLocks m j} ↔
      L.kind = "fast" ∧ ∃ B, AC.deepest n.fg.toFrame {B | B ∈ Path n t C ∧
        AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} = some B ∧ L.block = ⟨B.root⟩ ∧
          L.last = AC.fastExpiry (par E S hn) n.ac.locks n.fg.toFrame t j := by
  have hself : Node.LockState.past m.locks j (noteOf m j C) j le_rfl = noteOf m j C :=
    ite_eq_left rfl
  have hCc := (hs.chains ⟨C.root⟩).2 ⟨C, hC, rfl⟩
  -- the same blocks have half support, and conflict with no lock
  have key {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) (hne : (⟨B.root⟩ : Name S rho hn) ≠ ⊥) :
      (⟨B.root⟩ : Name S rho hn) ∈ {X ∈ HalfSupport (fun _ A => A.ncard)
          (fun s => ↑((today S rho c Y η).committee s)) j
            (Node.LockState.past m.locks j (noteOf m j C) j le_rfl) |
          ∀ M ∈ {L | ∃ i < j, (i, L) ∈ oldLocks m j}, OneChain X M.block} ↔
        B ∈ {B | B ∈ Path n t C ∧ AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} := by
    rw [hself]
    have h1 : (∃ R, (noteOf m j C).result = some R ∧ (⟨B.root⟩ : Name S rho hn) ≤ R) ↔
        n.fg.toFrame.Anc B C := by
      rw [← hs.le B hB C hC]
      exact ⟨fun ⟨R, e, h⟩ => by cases e; exact h, fun h => ⟨_, rfl, h⟩⟩
    have h2 : (↑((today S rho c Y η).committee j) : Set V).ncard ≤ 2 * (support
        (countLook m j).resolved (countLook m j).all (⟨B.root⟩ : Name S rho hn)).ncard ↔
          AC.FastTest (par E S hn) n.ac n.fg.toFrame j B := by
      rw [support_card hs hv hB, Set.ncard_coe_finset, ← hcom]
      rfl
    have h3 := conflicts_iff hs h hin ht hB
    constructor
    · rintro ⟨⟨a, b⟩, d⟩
      exact ⟨⟨⟨hB, fun e => hne (Name.ext e), h1.1 a⟩, h3.1 d⟩, h2.1 b⟩
    · rintro ⟨⟨⟨-, -, a⟩, d⟩, b⟩
      exact ⟨⟨h1.2 a, h2.2 b⟩, h3.2 d⟩
  have hex := expiry_eq hs h ht
  have hsub : {B | B ∈ Path n t C ∧ AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} ⊆
      n.fg.toFrame.tree := fun _ h => h.1.1.1
  constructor
  · rintro ⟨hk, hne, hx, hL, hmax⟩
    obtain ⟨⟨R, e, hLR⟩, -⟩ := id hL.1
    rw [hself] at e
    cases e
    obtain ⟨B, hB, e⟩ := hs.below hC hr hLR
    obtain ⟨k, b, x⟩ := L
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = b := Name.ext e
    have hBS := (key hB hne).1 hL
    obtain ⟨D, hD⟩ := AC.exists_deepest hs.ok hsub ⟨B, hBS⟩
    have hDS := (AC.deepest_mem hD).1
    have hDt := hsub hDS
    refine ⟨hk, D, hD, le_antisymm ((hs.le B hB D hDt).2
      (AC.anc_deepest hs.ok hsub (chain_path hs.ok) hD B hBS)) (hmax ((key hDt ?_).2 hDS)),
        hx.trans hex⟩
    exact fun e => hDS.1.1.2.1 (congrArg Name.root e)
  · rintro ⟨hk, D, hD, e, hx⟩
    have hDS := (AC.deepest_mem hD).1
    have hDt := hsub hDS
    have hDne : (⟨D.root⟩ : Name S rho hn) ≠ ⊥ :=
      fun e => hDS.1.1.2.1 (congrArg Name.root e)
    refine ⟨hk, e ▸ hDne, hx.trans hex.symm, e ▸ (key hDt hDne).2 hDS, fun X hX => ?_⟩
    rw [e]
    obtain ⟨⟨R, e', hXR⟩, -⟩ := id hX.1
    rw [hself] at e'
    cases e'
    rcases hs.total _ hCc.1 _ hCc.2 X hXR with h | h
    · by_cases hb : X = ⊥
      · exact hb ▸ bot_le
      obtain ⟨B, hB, e⟩ := hs.below hC h hXR
      obtain rfl : (⟨B.root⟩ : Name S rho hn) = X := Name.ext e
      exact (hs.le B hB D hDt).2 (AC.anc_deepest hs.ok hsub (chain_path hs.ok) hD B
        ((key hB hb).1 hX))
    · exact h.trans ((hs.chains _).2 ⟨D, hDt, rfl⟩).2

/-- The locks of a node here with those that it writes, before it trims them. -/
@[expose] def withNew (m : TodayCalls.State (protocol S rho hn c Y η)) (j : Nat)
    (note : Note V (Name S rho hn)) : Set (Nat × Chain.Lock (Name S rho hn)) :=
  {x ∈ Node.LockState.locks m.locks | j < x.2.last} ∪ {x | x.1 = j ∧
    x.2 ∈ (Today.locks (fun _ A => A.ncard) (fun s => ↑((today S rho c Y η).committee s))
      S.k S.c).writes j (Node.LockState.past m.locks j note) {L | ∃ i < j, (i, L) ∈ oldLocks m j}}

private theorem write_none {note : Note V (Name S rho hn)} (hn' : note.result = none) :
    Node.LockState.locks ((protocol S rho hn c Y η).keeper.write m.locks m.limits j note) =
      withNew m j note := ite_eq_left hn'

private theorem write_some {note : Note V (Name S rho hn)} (hn' : note.result ≠ none) :
    Node.LockState.locks ((protocol S rho hn c Y η).keeper.write m.locks m.limits j note) =
      (fun x => (x.1, m.limits.pull x.2 x.2)) '' withNew m j note := ite_eq_right hn'

omit [Ordered S rho hn] [DecidableEq V] in
/-- The saved results after the count of slot `j`: only that of `j` changes. -/
theorem count_saved (n : NodeState (goldilocksNode (par E S hn))) (t : Time) (j : Nat) :
    (AC.updateConfirmation (par E S hn) n.ac n.fg.toFrame t j).saved =
      Function.update n.ac.saved j
        ((AC.getConfirmation (par E S hn) n.ac n.fg.toFrame j).map Block.root) := by
  unfold AC.updateConfirmation
  dsimp only
  split
  · rfl
  · split_ifs
    · rfl
    · unfold AC.updateLatestConfirmed
      split_ifs <;> rfl

/-- The locks that today's node writes for a result `C` of slot `j`, before they are trimmed. -/
@[expose] def newLocks (n : NodeState (goldilocksNode (par E S hn))) (t : Time) (j : Nat)
    (C : TBlock E S hn) : Set AC.Lock :=
  {l | (∃ B, AC.deepest n.fg.toFrame {B | B ∈ Path n t C ∧
      AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} = some B ∧
        l = ⟨B.root, j, true, AC.fastExpiry (par E S hn) n.ac.locks n.fg.toFrame t j⟩) ∨
    ∃ B, AC.deepest n.fg.toFrame {B | B ∈ Path n t C ∧ Slow n.ac n.fg.toFrame j B} = some B ∧
      l = ⟨B.root, j, false, j + S.k⟩}

omit [Ordered S rho hn] [DecidableEq V] in
theorem count_locks {C : TBlock E S hn}
    (hG : AC.getConfirmation (par E S hn) n.ac n.fg.toFrame j = some C) :
    (AC.updateConfirmation (par E S hn) n.ac n.fg.toFrame t j).locks =
      AC.liveLocks (par E S hn) (n.ac.locks ∪ newLocks n t j C) n.fg.toFrame t := by
  refine (AC.updateConfirmation_locks_of_some hG).trans ?_
  unfold AC.addLocks
  have hS : {B | B ∈ Path n t C ∧ ∀ i : Int, (j : Int) - (par E S hn).k < i → i < j →
      ∃ X ∈ n.fg.toFrame.tree, Function.update n.ac.saved j (some C.root) i = some X.root ∧
        n.fg.toFrame.Anc B X} = {B | B ∈ Path n t C ∧ Slow n.ac n.fg.toFrame j B} := by
    ext B
    refine and_congr_right fun _ => forall_congr' fun i => forall₂_congr fun _ hi => ?_
    rw [Function.update_of_ne (by omega)]
  refine congrArg (fun L => AC.liveLocks _ (n.ac.locks ∪ L) _ _) (Set.ext fun l => ?_)
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases AC.mem_newLocks.1 hp with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩
    · exact .inl ⟨B, hB, rfl⟩
    · exact .inr ⟨B, hS ▸ hB, rfl⟩
  · rintro (⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
    · exact ⟨_, AC.mem_newLocks.2 (.inl ⟨B, hB, rfl⟩), rfl⟩
    · exact ⟨_, AC.mem_newLocks.2 (.inr ⟨B, hS.symm ▸ hB, rfl⟩), rfl⟩

/-- **What is known of today's locks and results stays true** when it counts slot `j`. -/
theorem LocksIn.count {K : Known (Name S rho hn)} (hs : Sees S rho hn n.fg.toFrame K)
    (hin : LocksIn rho j n.ac) (hsv : SavedIn K n.ac) (t : Time) :
    let A' := AC.updateConfirmation (par E S hn) n.ac n.fg.toFrame t j
    LocksIn rho (j + 1) A' ∧ SavedIn K A' := by
  intro A'
  have hsaved : A'.saved = _ := count_saved n t j
  have hself : A'.saved j =
      (AC.getConfirmation (par E S hn) n.ac n.fg.toFrame j).map Block.root := by
    rw [hsaved]
    exact Function.update_self ..
  have hold {i : Int} (hi : i ≠ j) : A'.saved i = n.ac.saved i := by
    rw [hsaved]
    exact Function.update_of_ne hi ..
  have hcon : ∀ C, AC.getConfirmation (par E S hn) n.ac n.fg.toFrame j = some C →
      C ∈ n.fg.toFrame.tree := fun C h => (AC.deepest_mem h).1.1
  have hsv' : SavedIn K A' := by
    refine ⟨fun i hi => (hold (by omega)).trans (hsv.neg i hi), fun i R hR => ?_⟩
    by_cases hij : i = j
    · subst hij
      rw [hself] at hR
      obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.1 hR
      exact ((hs.chains _).2 ⟨C, hcon C hC, rfl⟩).1
    · exact hsv.known i R ((hold hij).symm.trans hR)
  refine ⟨?_, hsv'⟩
  have hslot {i : Nat} (hi : i < j) : (i : Int) ≠ j := by omega
  cases hG : AC.getConfirmation (par E S hn) n.ac n.fg.toFrame j with
  | none =>
    have hAl : A'.locks = n.ac.locks := AC.updateConfirmation_locks_of_none hG
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl R hR => ?_, ?_⟩
    · exact (hin.slot l (hAl ▸ hl)).trans j.lt_succ_self
    · exact hin.expiry l (hAl ▸ hl)
    · have hl := hAl ▸ hl
      exact hin.below l hl R ((hold (hslot (hin.slot l hl))).symm.trans hR)
    · rw [hAl]
      exact hin.chain
  | some C =>
    have hC := hcon C hG
    rw [hG] at hself
    have hAl : A'.locks = _ := count_locks hG
    have hg := movesTo_viable hs
    -- today's locks after the count
    have hNL : ∀ l ∈ newLocks n t j C, l.slot = j ∧ l.expiry ≤ j + S.k ∧
        ∃ B ∈ Path n t C, B.root = l.block := by
      rintro l (⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
      · exact ⟨rfl, AC.fastExpiry_le .., B, (AC.deepest_mem hB).1.1, rfl⟩
      · exact ⟨rfl, le_rfl, B, (AC.deepest_mem hB).1.1, rfl⟩
    have hmem : ∀ l' ∈ A'.locks, ∃ l, l' = { l with block := l'.block } ∧ ∃ B ∈ n.fg.toFrame.tree,
        l'.block = (n.fg.toFrame.viableAncestor B).root ∧ B.root = l.block ∧
          (l ∈ n.ac.locks ∧ n.fg.toFrame.viableAncestor B ∈
            AC.liveLockBlocks (par E S hn) n.ac.locks n.fg.toFrame t ∨
              l ∈ newLocks n t j C ∧ B ∈ Path n t C) := by
      intro l' hl'
      rw [hAl] at hl'
      obtain ⟨l, hl, B, hB, e, he, rfl⟩ := hl'
      refine ⟨l, rfl, B, hB, rfl, e, hl.imp (fun hl => ⟨hl, ?_⟩) fun hl => ⟨hl, ?_⟩⟩
      · exact ⟨AC.mem_of_anc (hg.back B hB).1 hB, _, ⟨l, hl, B, hB, e, he, rfl⟩, rfl⟩
      · obtain ⟨-, -, B', hB', e'⟩ := hNL l hl
        exact hs.ok.coherent.1 hB'.1.1 hB (e'.trans e.symm) ▸ hB'
    have hle {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) :
        (⟨(n.fg.toFrame.viableAncestor B).root⟩ : Name S rho hn) ≤ ⟨B.root⟩ :=
      (hs.le _ (AC.mem_of_anc (hg.back B hB).1 hB) B hB).2 (hg.back B hB).1
    have hPC {B : TBlock E S hn} (hB : B ∈ Path n t C) : (⟨B.root⟩ : Name S rho hn) ≤ ⟨C.root⟩ :=
      (hs.le B hB.1.1 C hC).2 hB.1.2.2
    have hCc := (hs.chains ⟨C.root⟩).2 ⟨C, hC, rfl⟩
    -- a new lock and an old one: neither conflicts with the highest live lock
    have mixed {B B' : TBlock E S hn} (hB' : B' ∈ n.fg.toFrame.tree)
        (hl : n.fg.toFrame.viableAncestor B ∈
          AC.liveLockBlocks (par E S hn) n.ac.locks n.fg.toFrame t) (hP : B' ∈ Path n t C) :
        OneChain (⟨(n.fg.toFrame.viableAncestor B).root⟩ : Name S rho hn)
          ⟨(n.fg.toFrame.viableAncestor B').root⟩ := by
      obtain ⟨H, hH⟩ := AC.exists_deepest hs.ok (fun _ h => h.1) ⟨_, hl⟩
      have hHt := (AC.deepest_mem hH).1.1
      have h1 := (hs.le _ hl.1 H hHt).2
        (AC.anc_deepest hs.ok (fun _ h => h.1) (hin.live hs t) hH _ hl)
      have h3 : Goldilocks.Compatible n.fg.toFrame.tree B' H :=
        by_contra fun hc => hP.2 ⟨H, hH, hc⟩
      rcases (hs.oneChain hB' hHt).2 h3 with h3 | h3
      · exact hs.total _ ((hs.chains ⟨H.root⟩).2 ⟨H, hHt, rfl⟩).1 _ h1 _ ((hle hB').trans h3)
      · exact hs.total _ ((hs.chains ⟨B'.root⟩).2 ⟨B', hB', rfl⟩).1 _ (h1.trans h3) _ (hle hB')
    refine ⟨fun l' hl' => ?_, fun l' hl' => ?_, fun l' hl' R hR => ?_, fun l₁ hl₁ l₂ hl₂ => ?_⟩
    · obtain ⟨l, e, B, -, -, -, ⟨hl, -⟩ | ⟨hl, -⟩⟩ := hmem l' hl' <;> rw [e]
      · exact (hin.slot l hl).trans j.lt_succ_self
      · exact (hNL l hl).1.trans_lt j.lt_succ_self
    · obtain ⟨l, e, B, -, -, -, ⟨hl, -⟩ | ⟨hl, -⟩⟩ := hmem l' hl' <;> rw [e]
      · exact hin.expiry l hl
      · change l.expiry ≤ l.slot + S.k
        rw [(hNL l hl).1]
        exact (hNL l hl).2.1
    · obtain ⟨l, e, B, hB, eB, e', ⟨hl, -⟩ | ⟨hl, hP⟩⟩ := hmem l' hl'
      · rw [e] at hR
        rw [eB]
        refine (hle hB).trans (e' ▸ hin.below l hl R ?_)
        exact (hold (hslot (hin.slot l hl))).symm.trans hR
      · rw [e] at hR
        change A'.saved l.slot = _ at hR
        rw [(hNL l hl).1, hself] at hR
        cases hR
        rw [eB]
        exact (hle hB).trans (hPC hP)
    · obtain ⟨l, -, B, hB, eB, e, h3⟩ := hmem l₁ hl₁
      obtain ⟨l', -, B', hB', eB', e', h4⟩ := hmem l₂ hl₂
      rw [eB, eB']
      rcases h3 with ⟨h3, h3'⟩ | ⟨-, h3⟩ <;> rcases h4 with ⟨h4, h4'⟩ | ⟨-, h4⟩
      · exact (hs.oneChain h3'.1 h4'.1).2 (hin.live hs t _ h3' _ h4')
      · exact mixed hB' h3' h4
      · exact (mixed hB h4' h3).symm
      · exact hs.total _ hCc.1 _ ((hle hB).trans (hPC h3)) _ ((hle hB').trans (hPC h4))

/-- **Both nodes write the same locks** when they count slot `j`, and save the same result. -/
theorem locks_count (hs : Sees S rho hn n.fg.toFrame m.known)
    (h : SameLocks c Y η n (4 * j + 6) m) (hin : LocksIn rho j n.ac)
    (ht : (par E S hn).slot t = j + 1) (hsv : SavedIn m.known n.ac)
    (hv : SameView j (countLook m j) (countView n.ac n.fg.toFrame j))
    (hcom : (par E S hn).committeeSize = ((today S rho c Y η).committee j).card) :
    let A' := AC.updateConfirmation (par E S hn) n.ac n.fg.toFrame t j
    SameLocks c Y η { n with ac := A' } (4 * j + 6) (m.count j) ∧ LocksIn rho (j + 1) A' ∧
      SavedIn m.known A' := by
  intro A'
  have h2 : 2 ≤ S.k := (par E S hn).two_le_k
  rw [count_eq hs hv]
  have hsaved : A'.saved = _ := count_saved n t j
  have hself : A'.saved j =
      (AC.getConfirmation (par E S hn) n.ac n.fg.toFrame j).map Block.root := by
    rw [hsaved]
    exact Function.update_self ..
  have hold {i : Int} (hi : i ≠ j) : A'.saved i = n.ac.saved i := by
    rw [hsaved]
    exact Function.update_of_ne hi ..
  have hcon : ∀ C, AC.getConfirmation (par E S hn) n.ac n.fg.toFrame j = some C →
      C ∈ n.fg.toFrame.tree := fun C h => (AC.deepest_mem h).1.1
  have hres : ∀ i : Nat, (4 * j + 6 - 2) / 4 ≤ i + S.k →
      (if i = j then resultOf n j else if j < i + S.k then Node.LockState.results m.locks i
        else none) = (A'.saved i).map (Name.mk (S := S) (rho := rho) (hn := hn)) := by
    intro i hi
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, hself, Option.map_map]
      rfl
    · rw [ite_eq_right hij, ite_eq_left (by omega), hold (Int.ofNat_inj.not.2 hij)]
      exact h.results i (by omega)
  have hT : (4 * j + 6 - 1) / 4 = j + 1 := by omega
  cases hG : AC.getConfirmation (par E S hn) n.ac n.fg.toFrame j with
  | none =>
    have hAl : A'.locks = n.ac.locks := by
      exact AC.updateConfirmation_locks_of_none hG
    have hnone : resultOf (rho := rho) n j = none := by rw [resultOf, hG]; rfl
    have hself' {note : Note V (Name S rho hn)} (hn' : note.result = none) (hi : j ≤ j) :
        (Node.LockState.past m.locks j note j hi).result = none :=
      (congrArg Note.result (ite_eq_left rfl)).trans hn'
    rw [hnone] at hres ⊢
    have hmem : ∀ i L, (i, L) ∈ Node.LockState.locks ((protocol S rho hn c Y η).keeper.write m.locks
        m.limits j ⟨(countLook m j).resolved, (countLook m j).all, none⟩) ↔
          (i, L) ∈ Node.LockState.locks m.locks ∧ j < L.last := by
      intro i L
      rw [write_none rfl]
      refine ⟨fun hL => hL.elim id ?_, .inl⟩
      rintro ⟨-, ⟨-, ⟨-, hR⟩, -⟩ | ⟨-, -, -, ⟨⟨⟨R, hR, -⟩, -⟩, -⟩, -⟩⟩
      · obtain ⟨R, hR, -⟩ := hR j le_rfl (by omega)
        rw [hself' rfl] at hR
        cases hR
      · rw [hself' rfl] at hR
        cases hR
    refine ⟨⟨fun i L hr hl hk => ?_, fun i x C₀ hb hr hl => ?_, fun i L hL => ?_, hres⟩,
      hin.count hs hsv t⟩
    · change _ ↔ _ ∈ A'.locks
      rw [hmem, hAl, h.fast i L hr hl hk]
      exact and_iff_left (by omega)
    · change _ ↔ ∃ D, _ ∧ _ ∈ A'.locks
      rw [hAl, ← h.slow i x C₀ hb hr hl]
      constructor
      · rintro ⟨L, hL, h'⟩
        exact ⟨L, ((hmem i L).1 hL).1, h'⟩
      · rintro ⟨L, hL, h1, h3, h4⟩
        exact ⟨L, (hmem i L).2 ⟨hL, by omega⟩, h1, h3, h4⟩
    · exact h.passed i L ((hmem i L).1 hL).1
  | some C =>
    have hC := hcon C hG
    have hAl : A'.locks = _ := count_locks hG
    have hR : resultOf (rho := rho) n j = some ⟨C.root⟩ := by rw [resultOf, hG]; rfl
    rw [hR] at hres ⊢
    rw [hG] at hself
    have hself₀ : ∀ hi : j ≤ j,
        (Node.LockState.past m.locks j (noteOf m j C) j hi).result = some ⟨C.root⟩ :=
      fun _ => congrArg Note.result (ite_eq_left rfl)
    have hf := fast_same hs h hin ht hv hcom hC
    have hsl := slow_same hs h hin ht hsv h2 hC
    -- the same locks before they are trimmed
    have h₁ : SameLocks c Y η
        { n with ac := { A' with locks := n.ac.locks ∪ newLocks n t j C } } (4 * j + 6)
        { m with locks := ⟨fun i => if i = j then some ⟨C.root⟩ else if j < i + S.k then
          Node.LockState.results m.locks i else none, withNew m j (noteOf m j C)⟩ } := by
      refine ⟨fun i L hr hl hk => ?_, fun i x C₀ hb hr hl => ?_, fun i L hL => ?_, hres⟩
      · refine or_congr ((and_iff_left (show j < L.last by omega)).trans (h.fast i L hr hl hk)) ?_
        constructor
        · rintro ⟨rfl, hL | hL⟩
          · exact absurd (hk.symm.trans hL.1) (by decide)
          · obtain ⟨-, B, hB, e, hx⟩ := (hf L hr).1 hL
            exact .inl ⟨B, hB, by rw [e, hx]⟩
        · rintro (⟨B, hB, e⟩ | ⟨B, hB, e⟩)
          · obtain ⟨e₁, rfl, -, e₂⟩ := AC.Lock.mk.inj e
            exact ⟨rfl, .inr ((hf L hr).2 ⟨hk, B, hB, Name.ext e₁, e₂⟩)⟩
          · cases (AC.Lock.mk.inj e).2.2.1
      · constructor
        · rintro ⟨L, ⟨hL, -⟩ | ⟨rfl, hL | hL⟩, hk, rfl, hCL⟩
          · obtain ⟨D, hD, hD'⟩ := (h.slow i L.last C₀ hb hr hl).1 ⟨L, hL, hk, rfl, hCL⟩
            exact ⟨D, hD, .inl hD'⟩
          · obtain ⟨B, hB, hCB⟩ := (hsl C₀ hb hr).1 ⟨L, hL, hCL⟩
            exact ⟨_, hCB, .inr (.inr ⟨B, hB, by rw [hL.2.2]⟩)⟩
          · exact absurd (hk.symm.trans hL.1) (by decide)
        · rintro ⟨D, hCD, hD | ⟨B, hB, e⟩ | ⟨B, hB, e⟩⟩
          · obtain ⟨L, hL, h1, h3, h4⟩ := (h.slow i x C₀ hb hr hl).2 ⟨D, hCD, hD⟩
            exact ⟨L, .inl ⟨hL, show j < L.last by omega⟩, h1, h3, h4⟩
          · cases (AC.Lock.mk.inj e).2.2.1
          · obtain ⟨e₁, rfl, -, rfl⟩ := AC.Lock.mk.inj e
            obtain ⟨L, hL, hCL⟩ := (hsl C₀ hb hr).2 ⟨B, hB, hCD.trans (Name.ext e₁).le⟩
            exact ⟨L, .inr ⟨rfl, .inl hL⟩, hL.1, hL.2.2, hCL⟩
      · have hCc := ((hs.chains ⟨C.root⟩).2 ⟨C, hC, rfl⟩).1
        rcases hL with ⟨hL, -⟩ | ⟨rfl, hL | hL⟩
        · exact h.passed i L hL
        · obtain ⟨R, hR', hLR⟩ := hL.2.1.2 i le_rfl (by omega)
          rw [hself₀] at hR'
          cases hR'
          exact ⟨.inr (.inl hL.1), hs.down _ hCc _ hLR⟩
        · obtain ⟨R, hR', hLR⟩ := hL.2.2.2.1.1.1
          rw [hself₀] at hR'
          cases hR'
          exact ⟨.inl hL.1, hs.down _ hCc _ hLR⟩
    have hg := movesTo_viable hs
    refine ⟨h₁.moved hs hg (mv := fun L => m.limits.pull L L) rfl (fun i L' => ?_) (fun l' => ?_)
      (fun _ => rfl) (fun L₀ hr => ⟨ite_eq_left hr, fun B hB e => pull_block hs hg
        (fun _ _ h => h) hB e fun A hA hAB => iff_of_true (.inr hA)
          (.inr (e ▸ (hs.le A hA.1 B hB).2 hAB))⟩) (fun L₀ hr => pull_passed _ hr) hres,
      hin.count hs hsv t⟩
    · rw [hT, write_some (by simp only [ne_eq, reduceCtorEq, not_false_eq_true])]
      constructor
      · rintro ⟨⟨i, L⟩, hL, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine ⟨L, hL, ?_, rfl⟩
        rcases hL with ⟨-, hL⟩ | ⟨-, hL | hL⟩
        · exact hL
        · have : L.last = j + S.k := hL.2.2
          omega
        · have h1 : L.last = _ := hL.2.2.1.trans (expiry_eq hs h ht)
          have h3 := AC.le_fastExpiry (par E S hn) n.ac.locks n.fg.toFrame t j hin.expiry
            (by omega)
          omega
      · rintro ⟨L, hL, -, rfl⟩
        exact ⟨(i, L), hL, rfl⟩
    · change l' ∈ A'.locks ↔ _
      rw [hAl, hT, ← ht]
      exact Iff.rfl

end Count

/-! ## A restart, and all other calls -/

/-- **A restart leaves both the same locks**, and no result. -/
theorem locks_restart (h : SameLocks c Y η n T m) (y : Fin (par E S hn).n) (T' : Nat) :
    SameLocks c Y η { n with ac := (AC.acRestart (par E S hn) y n.ac n.fg.toFrame t).1 } T
      (m.take T' .restart) where
  fast := h.fast
  slow := h.slow
  passed := h.passed
  results _ _ := rfl

theorem LocksIn.restart {A : AC.ACState (par E S hn).n} {j : Nat} (h : LocksIn rho j A)
    (Φ : TFrame E S hn) (y : Fin (par E S hn).n) :
    LocksIn rho j (AC.acRestart (par E S hn) y A Φ t).1 where
  slot := h.slot
  expiry := h.expiry
  below _ _ _ hR := nomatch hR
  chain := h.chain

omit [Ordered S rho hn] [DecidableEq V] in
/-- With optimistic confirmation off, a receipt writes no lock. -/
theorem optimistic_off (ho : S.optimistic = false) (A : AC.ACState (par E S hn).n)
    (Φ : TFrame E S hn) (t : Time) : AC.optimisticConfirmation (par E S hn) A Φ t = A := by
  have : AC.optimisticSelect (par E S hn) A Φ t = none := ite_eq_left (.inr (.inr (.inr ho)))
  unfold AC.optimisticConfirmation
  rw [this]

end Consensus.Layers.Slots.TodayRun
end
