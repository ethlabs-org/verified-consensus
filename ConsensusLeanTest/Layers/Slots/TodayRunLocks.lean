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
* `locks_count` (`TodayRunCount`): it counts a slot, saves the result and writes new locks, here by
  `State.count` and today by `updateConfirmation`.
* `locks_check` (`TodayRunCheck`): it confirms a block early, if this is switched on.
* `locks_restart`: it restarts.

Both sides move a lock back to the highest block below it that can stay, and `SameLocks.moved` says
that this keeps them the same (`MovesTo`). The votes that oppose a lock must be of the committee,
since the count here leaves out all others.

`on` is the switch for optimistic confirmation. With it a vote moves only locks of earlier slots
(`GivesUp`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Framed

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool} [Ordered S rho hn]
  {c Y η : Time} {n n' : NodeState (goldilocksNode (par E S hn))}
  {m m' : TodayCalls.State (protocol S rho hn c Y η on)} {T : Nat} {t : Time}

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
have expired. Where a lock goes may depend on the slot in which it was written. -/
theorem SameLocks.moved (h : SameLocks c Y η n T m) (hs : Sees S rho hn n.fg.toFrame m.known)
    {stays : Nat → TBlock E S hn → Prop} {g : Nat → TBlock E S hn → TBlock E S hn}
    (hg : ∀ i, MovesTo n.fg.toFrame (stays i) (g i))
    {mv : Nat → Chain.Lock (Name S rho hn) → Chain.Lock (Name S rho hn)}
    (hk : m'.known = m.known)
    (hm : ∀ i L', (i, L') ∈ Node.LockState.locks m'.locks ↔
      ∃ L, (i, L) ∈ Node.LockState.locks m.locks ∧ (T - 1) / 4 ≤ L.last ∧ L' = mv i L)
    (ht : ∀ l', l' ∈ n'.ac.locks ↔ ∃ l ∈ n.ac.locks, ∃ B ∈ n.fg.toFrame.tree, B.root = l.block ∧
      (T - 1) / 4 ≤ l.expiry ∧ l' = { l with block := (g l.slot B).root })
    (last : ∀ i L, (mv i L).last = L.last)
    (above : ∀ i L, m.known.root ≤ L.block → (mv i L).kind = L.kind ∧
      ∀ B ∈ n.fg.toFrame.tree, L.block = ⟨B.root⟩ → (mv i L).block = ⟨(g i B).root⟩)
    (other : ∀ i L, ¬ m.known.root ≤ L.block →
      (mv i L).kind = "passed" ∧ (mv i L).block < m.known.root)
    (results : ∀ i, (T - 2) / 4 ≤ i + S.k →
      Node.LockState.results m'.locks i = (n'.ac.saved i).map Name.mk) :
    SameLocks c Y η n' T m' := by
  have tree {a : Name S rho hn} (ha : a ∈ m.known.chains) (hr : m.known.root ≤ a) :
      ∃ B ∈ n.fg.toFrame.tree, a = ⟨B.root⟩ := by
    obtain ⟨B, hB, e⟩ := (hs.chains a).1 ⟨ha, hr⟩
    exact ⟨B, hB, (Name.ext e).symm⟩
  have hgt {i : Nat} {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) :
      g i B ∈ n.fg.toFrame.tree := AC.mem_of_anc ((hg i).back B hB).1 hB
  have hroot {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) :
      m.known.root ≤ (⟨B.root⟩ : Name S rho hn) := ((hs.chains _).2 ⟨B, hB, rfl⟩).2
  -- a block up to which a lock is moved back can stay, and is up to any other lock above it
  have low {i : Nat} {C : Name S rho hn} (hC : m.known.root ≤ C) {A B : TBlock E S hn}
      (hA : A ∈ n.fg.toFrame.tree) (hB : B ∈ n.fg.toFrame.tree) (hCA : C ≤ ⟨(g i A).root⟩)
      (hCB : C ≤ ⟨B.root⟩) : C ≤ ⟨(g i B).root⟩ := by
    obtain ⟨X, hX, e⟩ := hs.below hB hC hCB
    obtain rfl : (⟨X.root⟩ : Name S rho hn) = C := Name.ext e
    exact (hs.le X hX _ (hgt hB)).2 ((hg i).highest B hB X hX ((hs.le X hX B hB).1 hCB)
      ((hg i).down X hX _ (hgt hA) ((hs.le X hX _ (hgt hA)).1 hCA) ((hg i).back A hA).2))
  have back {i : Nat} {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) :
      (⟨(g i B).root⟩ : Name S rho hn) ≤ ⟨B.root⟩ := (hs.le _ (hgt hB) B hB).2 ((hg i).back B hB).1
  refine ⟨fun i L' hr hl hf => ?_, fun i x C hC hr hl => ?_, fun i L' hL' => ?_, results⟩
  · rw [hk] at hr
    rw [hm, ht]
    constructor
    · rintro ⟨L, hL, hx, rfl⟩
      by_cases hr' : m.known.root ≤ L.block
      swap
      · exact absurd ((other i L hr').1.symm.trans hf) (by decide)
      obtain ⟨hk', hb⟩ := above i L hr'
      obtain ⟨B, hB, e⟩ := tree (h.passed i L hL).2 hr'
      refine ⟨_, (h.fast i L hr' hx (hk'.symm.trans hf)).1 hL, B, hB,
        (congrArg Name.root e).symm, hx, ?_⟩
      rw [hb B hB e, last]
    · rintro ⟨⟨b, i', f, x⟩, hl', B, hB, e, hx, e'⟩
      obtain rfl : B.root = b := e
      obtain ⟨k, ⟨b'⟩, x'⟩ := L'
      obtain rfl : k = "fast" := hf
      dsimp only at e'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := AC.Lock.mk.inj e'
      obtain ⟨h1, h2⟩ := above i ⟨"fast", ⟨B.root⟩, x'⟩ (hroot hB)
      exact ⟨_, (h.fast i ⟨"fast", ⟨B.root⟩, x'⟩ (hroot hB) hx rfl).2 hl', hx,
        lock_ext h1 (h2 B hB rfl) (last _ _)⟩
  · rw [hk] at hr
    constructor
    · rintro ⟨L', hL', hf, rfl, hCL⟩
      obtain ⟨L, hL, hx, rfl⟩ := (hm i L').1 hL'
      by_cases hr' : m.known.root ≤ L.block
      swap
      · exact absurd ((other i L hr').1.symm.trans hf) (by decide)
      obtain ⟨hk', hb⟩ := above i L hr'
      obtain ⟨A, hA, e⟩ := tree (h.passed i L hL).2 hr'
      rw [hb A hA e] at hCL
      obtain ⟨D, hCD, hD⟩ := (h.slow i L.last C hC hr hx).1
        ⟨L, hL, hk'.symm.trans hf, rfl, e ▸ hCL.trans (back hA)⟩
      obtain ⟨B, hB, e'⟩ := h.in_tree hs hD hx (hr.trans hCD)
      obtain rfl : (⟨B.root⟩ : Name S rho hn) = D := Name.ext e'
      refine ⟨⟨(g i B).root⟩, low hr hA hB hCL hCD, (ht _).2 ⟨_, hD, B, hB, rfl, hx, ?_⟩⟩
      rw [last]
    · rintro ⟨D, hCD, hD⟩
      obtain ⟨⟨b, i', f, x'⟩, hl', B, hB, e, hx, e'⟩ := (ht _).1 hD
      obtain rfl : B.root = b := e
      obtain ⟨d⟩ := D
      dsimp only at e'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := AC.Lock.mk.inj e'
      have hCB := hCD.trans (back hB)
      obtain ⟨L, hL, hf, rfl, hCL⟩ := (h.slow i x C hC hr hx).2 ⟨⟨B.root⟩, hCB, hl'⟩
      obtain ⟨hk', hb⟩ := above i L (hr.trans hCL)
      obtain ⟨A, hA, e⟩ := tree (h.passed i L hL).2 (hr.trans hCL)
      refine ⟨mv i L, (hm _ _).2 ⟨L, hL, hx, rfl⟩, hk'.trans hf, last i L, ?_⟩
      rw [hb A hA e]
      exact low hr hB hA hCD (e ▸ hCL)
  · rw [hk]
    obtain ⟨L, hL, -, rfl⟩ := (hm i L').1 hL'
    have hp := h.passed i L hL
    by_cases hr' : m.known.root ≤ L.block
    · obtain ⟨hk', hb⟩ := above i L hr'
      obtain ⟨A, hA, e⟩ := tree hp.2 hr'
      refine ⟨?_, ?_⟩
      · rw [hk']
        exact hp.1.imp_right fun h => h.imp_right fun h => absurd hr' h.not_ge
      · rw [hb A hA e]
        exact ((hs.chains _).2 ⟨_, hgt hA, rfl⟩).1
    · have ho := other i L hr'
      exact ⟨.inr (.inr ho.2), hs.down _ ((hs.chains _).2
        ⟨_, hs.ok.rooted.1, congrArg Name.root hs.root.symm⟩).1 _ ho.2.le⟩

/-! ## Today's locks -/

/-- **What is known of today's locks**: they end within `k` slots, and all lie on one chain. Without
optimistic confirmation they were written after slots before `j`, and each lies at or below the
result of its slot, if this is still saved. -/
structure LocksIn (rho : Run (compiled (goldilocks S)) E) (on : Bool) [Ordered S rho hn] (j : Nat)
    (A : AC.ACState (par E S hn).n) : Prop where
  slot : on = false → ∀ l ∈ A.locks, l.slot < j
  expiry : ∀ l ∈ A.locks, l.expiry ≤ l.slot + S.k
  below : on = false → ∀ l ∈ A.locks, ∀ R, A.saved l.slot = some R →
    (⟨l.block⟩ : Name S rho hn) ≤ ⟨R⟩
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

/-- Moving locks back keeps all this. -/
theorem LocksIn.moved {A A' : AC.ACState (par E S hn).n} (h : LocksIn rho on j A)
    (hs : Sees S rho hn Φ K) {g : Nat → TBlock E S hn → TBlock E S hn}
    (hg : ∀ i, ∀ B ∈ Φ.tree, Φ.Anc (g i B) B)
    (hc : ∀ i i', ∀ B ∈ Φ.tree, ∀ B' ∈ Φ.tree, Goldilocks.Compatible Φ.tree B B' →
      Goldilocks.Compatible Φ.tree (g i B) (g i' B')) (hA : A'.saved = A.saved)
    (hl : ∀ l' ∈ A'.locks, ∃ l ∈ A.locks, ∃ B ∈ Φ.tree, B.root = l.block ∧
      l' = { l with block := (g l.slot B).root }) : LocksIn rho on j A' := by
  have hgt {i : Nat} {B : TBlock E S hn} (hB : B ∈ Φ.tree) : g i B ∈ Φ.tree :=
    AC.mem_of_anc (hg i B hB) hB
  refine ⟨fun ho l' hl' => ?_, fun l' hl' => ?_, fun ho l' hl' R hR => ?_, fun l₁ hl₁ l₂ hl₂ => ?_⟩
  · obtain ⟨l, hl, -, -, -, rfl⟩ := hl l' hl'
    exact h.slot ho l hl
  · obtain ⟨l, hl, -, -, -, rfl⟩ := hl l' hl'
    exact h.expiry l hl
  · obtain ⟨l, hl, B, hB, e, rfl⟩ := hl l' hl'
    refine le_trans ?_ (h.below ho l hl R (hA ▸ hR))
    rw [← e]
    exact (hs.le _ (hgt hB) B hB).2 (hg _ B hB)
  · obtain ⟨l₁, h₁, B₁, hB₁, e₁, rfl⟩ := hl l₁ hl₁
    obtain ⟨l₂, h₂, B₂, hB₂, e₂, rfl⟩ := hl l₂ hl₂
    have := h.chain l₁ h₁ l₂ h₂
    rw [← e₁, ← e₂] at this
    exact (hs.oneChain (hgt hB₁) (hgt hB₂)).2
      (hc _ _ B₁ hB₁ B₂ hB₂ ((hs.oneChain hB₁ hB₂).1 this))

/-- Today moves live locks back to blocks of the viable tree, or up to the root. -/
theorem movesTo_viable (hs : Sees S rho hn Φ K) :
    MovesTo Φ Φ.AncestorCandidate Φ.viableAncestor where
  down _ _ _ _ hAB h := Frame.ancestorCandidate_of_anc hs.ok hAB h
  back B hB := by
    obtain ⟨h1, h2, -⟩ := Frame.isViableAncestor_iff.1 (AC.viableAncestor_spec hs.ok hB)
    exact ⟨h1, h2⟩
  highest B hB A _ hAB h :=
    (Frame.isViableAncestor_iff.1 (AC.viableAncestor_spec hs.ok hB)).2.2 A hAB h

theorem LocksIn.live {A : AC.ACState (par E S hn).n} (h : LocksIn rho on j A)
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

/-- With a vote in slot `s + 1` a node gives up locks of this slot `i`. Without optimistic
confirmation it has no others. -/
abbrev GivesUp (on : Bool) (s i : Nat) : Prop := on = false ∨ i < s

/-- Where today's node moves a lock of slot `i` with this vote. -/
noncomputable abbrev voteMove (on : Bool) (Φ : TFrame E S hn) (W : AC.View (par E S hn).n)
    (s i : Nat) (B : TBlock E S hn) : TBlock E S hn :=
  if GivesUp on s i then AC.unlockTarget (par E S hn) Φ W s (Φ.viableAncestor B)
  else Φ.viableAncestor B

omit [Ordered S rho hn] [DecidableEq V] in
/-- What `unlock` keeps. -/
theorem mem_unlock {Φ : TFrame E S hn} (hΦ : FrameOK Φ) {A : Set AC.Lock}
    (hA : on = false → ∀ l ∈ A, l.slot < s) (l' : AC.Lock) :
    l' ∈ AC.unlock (par E S hn) A Φ t s W ↔ ∃ l ∈ A, ∃ B ∈ Φ.tree, B.root = l.block ∧
      (par E S hn).slot t ≤ l.expiry ∧
        l' = { l with block := (voteMove on Φ W s l.slot B).root } := by
  have key {l : AC.Lock} (hl : l ∈ A) (B X : TBlock E S hn) (hX : X = Φ.viableAncestor B) :
      (if (l.slot : Int) < s then
        ({ l with block := (AC.unlockTarget (par E S hn) Φ W s X).root } : AC.Lock)
          else { l with block := X.root }) =
            { l with block := (voteMove on Φ W s l.slot B).root } := by
    subst hX
    by_cases h : l.slot < s
    · rw [ite_eq_left (Int.ofNat_lt.2 h), voteMove, ite_eq_left (.inr h)]
    · rw [ite_eq_right (mt Int.ofNat_lt.1 h), voteMove,
        ite_eq_right fun h' => h (h'.elim (fun ho => hA ho l hl) id)]
  constructor
  · rintro ⟨_, ⟨l, hl, B, hB, e, he, rfl⟩, X, hX, e', rfl⟩
    refine ⟨l, hl, B, hB, e, he, ?_⟩
    have hAn := (Frame.isViableAncestor_iff.1 (AC.viableAncestor_spec hΦ hB)).1
    have hX' : X = Φ.viableAncestor B := hΦ.coherent.1 hX (AC.mem_of_anc hAn hB) e'
    rw [← key hl B X hX', hX']
  · rintro ⟨l, hl, B, hB, e, he, rfl⟩
    have hAn := (Frame.isViableAncestor_iff.1 (AC.viableAncestor_spec hΦ hB)).1
    exact ⟨_, ⟨l, hl, B, hB, e, he, rfl⟩, _, AC.mem_of_anc hAn hB, rfl, (key hl B _ rfl).symm⟩

/-- Today's moves for a vote, as moves back of blocks. -/
theorem movesTo_vote {Φ : TFrame E S hn} {K : Known (Name S rho hn)} (hs : Sees S rho hn Φ K)
    (W : AC.View (par E S hn).n) (s i : Nat) :
    MovesTo Φ (fun A => Φ.AncestorCandidate A ∧ (GivesUp on s i → A = Φ.F ∨ Few Φ W s A))
      (voteMove on Φ W s i) := by
  by_cases h : GivesUp on s i
  · have := movesTo_few hs W s
    refine ⟨fun A hA B hB hAB hB' => ?_, fun B hB => ?_, fun B hB A hA hAB hA' => ?_⟩
    · obtain ⟨h1, h2⟩ := this.down A hA B hB hAB ⟨hB'.1, hB'.2 h⟩
      exact ⟨h1, fun _ => h2⟩
    · obtain ⟨h1, h2, h3⟩ := this.back B hB
      rw [voteMove, ite_eq_left h]
      exact ⟨h1, h2, fun _ => h3⟩
    · rw [voteMove, ite_eq_left h]
      exact this.highest B hB A hA hAB ⟨hA'.1, hA'.2 h⟩
  · have := movesTo_viable hs
    refine ⟨fun A hA B hB hAB hB' => ⟨this.down A hA B hB hAB hB'.1, fun h' => absurd h' h⟩,
      fun B hB => ?_, fun B hB A hA hAB hA' => ?_⟩
    · rw [voteMove, ite_eq_right h]
      exact ⟨(this.back B hB).1, (this.back B hB).2, fun h' => absurd h' h⟩
    · rw [voteMove, ite_eq_right h]
      exact this.highest B hB A hA hAB hA'.1

/-- Blocks on one chain stay on one chain, whatever slots the locks are of. -/
theorem voteMove_compatible {Φ : TFrame E S hn} {K : Known (Name S rho hn)}
    (hs : Sees S rho hn Φ K) (W : AC.View (par E S hn).n) (s : Nat) :
    ∀ i i', ∀ B ∈ Φ.tree, ∀ B' ∈ Φ.tree, Goldilocks.Compatible Φ.tree B B' →
      Goldilocks.Compatible Φ.tree (voteMove on Φ W s i B) (voteMove on Φ W s i' B') := by
  intro i i' B hB B' hB' h
  have h1 := ((movesTo_vote (on := on) hs W s i).back B hB).1
  have h2 := ((movesTo_vote (on := on) hs W s i').back B' hB').1
  rcases h with h | h
  · exact Goldilocks.Anc.total hs.ok.coherent (h1.trans h) h2
  · exact Goldilocks.Anc.total hs.ok.coherent h1 (h2.trans h)

/-- **Both nodes move their locks to the same blocks** for the vote in slot `s + 1`, or for a
proposal. Then the locks have been moved, as the heads need it (`Settled`). -/
theorem locks_move (hs : Sees S rho hn n.fg.toFrame m.known) (h : SameLocks c Y η n (4 * s + 5) m)
    (hin : LocksIn rho on s n.ac) (ht : (par E S hn).slot t = s + 1) (hv : SameView s L W)
    (hr : Resolved n.fg.toFrame W)
    (hC : (par E S hn).committeeSize = ((today S rho c Y η).committee s).card)
    (hm : ∀ x X, (x, X) ∈ L.all ∨ (x, X) ∈ L.resolved → x ∈ (today S rho c Y η).committee s)
    (hk : m'.known = m.known)
    (hl : m'.locks = (protocol S rho hn c Y η on).keeper.move m.locks m.limits s L) :
    let n' : NodeState (goldilocksNode (par E S hn)) :=
      { n with ac := { n.ac with locks := AC.unlock (par E S hn) n.ac.locks n.fg.toFrame t s W } }
    SameLocks c Y η n' (4 * s + 5) m' ∧ Settled s n' m' ∧ LocksIn rho on s n'.ac := by
  intro n'
  have hg := movesTo_vote (on := on) hs W s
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
  have hT : (4 * s + 5 - 1) / 4 = s + 1 := by omega
  have hin' : LocksIn rho on s n'.ac := hin.moved hs (fun i B hB => ((hg i).back B hB).1)
    (voteMove_compatible hs W s) rfl fun l' hl' => by
      obtain ⟨l, hl, B, hB, e, -, e'⟩ := (hun l').1 hl'
      exact ⟨l, hl, B, hB, e, e'⟩
  let mv (i : Nat) (L₀ : Chain.Lock (Name S rho hn)) := m.limits.pull L₀ (if GivesUp on s i then
    givingUp (fun _ A => A.ncard) (fun s => ↑((today S rho c Y η).committee s)) s L L₀ else L₀)
  have hmem : ∀ i L', (i, L') ∈ Node.LockState.locks m'.locks ↔
      ∃ L₀, (i, L₀) ∈ Node.LockState.locks m.locks ∧ (4 * s + 5 - 1) / 4 ≤ L₀.last ∧
        L' = mv i L₀ := by
    intro i L'
    rw [hl, hT]
    cases on
    · refine exists_congr fun L₀ => and_congr_right fun _ => and_congr_right fun _ => ?_
      change _ ↔ L' = m.limits.pull L₀ _
      rw [ite_eq_left (.inl rfl)]
    · refine exists_congr fun L₀ => and_congr_right fun _ => and_congr_right fun _ => ?_
      change L' = m.limits.pull L₀ (if i < s then _ else L₀) ↔ L' = m.limits.pull L₀ _
      by_cases h : i < s
      · rw [ite_eq_left h, ite_eq_left (.inr h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h'.elim nofun h]
  have habove (i : Nat) (L₀ : Chain.Lock (Name S rho hn)) (hr : m.known.root ≤ L₀.block) :
      (mv i L₀).kind = L₀.kind ∧ ∀ B ∈ n.fg.toFrame.tree, L₀.block = ⟨B.root⟩ →
        (mv i L₀).block = ⟨(voteMove on n.fg.toFrame W s i B).root⟩ := by
    refine ⟨?_, fun B hB e => ?_⟩
    · refine (ite_eq_left hr).trans ?_
      by_cases h : GivesUp on s i
      · rw [ite_eq_left h]
        rfl
      · rw [ite_eq_right h]
    · refine pull_block hs (hg i) (fun _ _ h => h.1) hB e fun A hA hAB => ?_
      by_cases h : GivesUp on s i
      · rw [ite_eq_left h]
        exact (and_congr_right fun _ => forall_prop_of_true h).trans (hstay L₀ B hB e A hA hAB)
      · rw [ite_eq_right h]
        exact iff_of_true ⟨.inr hA, fun h' => absurd h' h⟩
          (.inr (e ▸ (hs.le A hA.1 B hB).2 hAB))
  refine ⟨h.moved hs hg hk hmem (fun l' => ?_) (fun i L₀ => ?_) habove
    (fun _ L₀ hr => pull_passed _ hr) (fun i hi => ?_), ⟨fun l' hl' => ?_, fun i L' hL' => ?_,
      fun t => hin'.live hs t⟩, hin'⟩
  · rw [hT, ← ht]
    exact hun l'
  · change (if GivesUp on s i then _ else L₀ : Chain.Lock (Name S rho hn)).last = _
    by_cases h : GivesUp on s i
    · rw [ite_eq_left h]
      rfl
    · rw [ite_eq_right h]
  · rw [hl]
    cases on <;> exact h.results i hi
  · obtain ⟨l, hl, B, hB, e, -, rfl⟩ := (hun l').1 hl'
    have := (hg l.slot).back B hB
    exact ⟨fun ho => hin.slot ho l hl, _, AC.mem_of_anc this.1 hB, rfl, this.2.1⟩
  · obtain ⟨L₀, hL₀, -, rfl⟩ := (hmem i L').1 hL'
    rw [hk]
    by_cases hr' : m.known.root ≤ L₀.block
    · obtain ⟨B, hB, e⟩ := (hs.chains _).1 ⟨(h.passed i L₀ hL₀).2, hr'⟩
      rw [(habove i L₀ hr').2 B hB (Name.ext e).symm]
      exact .inl ((hs.chains _).2 ⟨_, AC.mem_of_anc ((hg i).back B hB).1 hB, rfl⟩).2
    · exact .inr (pull_passed _ hr').2.le

end Settle

/-! ## A restart, and all other calls -/

/-- **A restart leaves both the same locks**, and no result. -/
theorem locks_restart (h : SameLocks c Y η n T m) (y : Fin (par E S hn).n) (T' : Nat) :
    SameLocks c Y η { n with ac := (AC.acRestart (par E S hn) y n.ac n.fg.toFrame t).1 } T
      (m.take T' .restart) where
  fast := h.fast
  slow := h.slow
  passed := h.passed
  results _ _ := rfl

theorem LocksIn.restart {A : AC.ACState (par E S hn).n} {j : Nat} (h : LocksIn rho on j A)
    (Φ : TFrame E S hn) (y : Fin (par E S hn).n) :
    LocksIn rho on j (AC.acRestart (par E S hn) y A Φ t).1 where
  slot := h.slot
  expiry := h.expiry
  below _ _ _ _ hR := nomatch hR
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
