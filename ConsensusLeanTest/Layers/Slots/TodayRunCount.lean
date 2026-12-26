module
public import ConsensusLeanTest.Layers.Slots.TodayRunLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastExpiry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Frame

public section

/-! # Both nodes write the same locks when they count

The rules for new locks differ, and it makes no difference:

* Today only the highest live lock is asked whether it conflicts with a new lock, and here all are.
  All live locks lie on one chain, so the answer is the same (`conflicts_all`).
* Without optimistic confirmation, today a new slow lock too must not conflict with a live lock, and
  here nothing is asked. It lies below the results of the last `k` slots, and so does each live lock
  below that of its own slot, so they never conflict (`slow_free`).
* With it, a live lock can be of a slot that has no result yet. Here the rule first writes as if
  there were no such lock, and the node then moves each new lock back to where no lock is against
  it. Today it looks for the deepest such block directly. As half support, and to lie below `k`
  results, is inherited by all blocks below, both find the same (`fast_same`, `slow_same`).

This uses what is known of today's locks: `LocksIn` and `SavedIn`. The count keeps these too. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Framed

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool} [Ordered S rho hn]
  {c Y η : Time} {n n' : NodeState (goldilocksNode (par E S hn))}
  {m m' : TodayCalls.State (protocol S rho hn c Y η on)} {T : Nat} {t : Time}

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
@[expose] def oldLocks (m : TodayCalls.State (protocol S rho hn c Y η on)) (j : Nat) :
    Set (Nat × Chain.Lock (Name S rho hn)) :=
  (fun x => (x.1, m.limits.pull x.2 x.2)) '' {x ∈ Node.LockState.locks m.locks | j < x.2.last}

variable (hs : Sees S rho hn n.fg.toFrame m.known) (hT : (T - 1) / 4 = j + 1)
  (h : SameLocks c Y η n T m) (hin : LocksIn rho on j n.ac) (ht : (par E S hn).slot t = j + 1)

include hs hT in
/-- **When it writes a lock, a node here trims its locks** to where today's live locks are. -/
theorem SameLocks.trim (h : SameLocks c Y η n T m) (ht : (par E S hn).slot t = j + 1)
    (hk : m'.known = m.known)
    (hf : n'.ac.locks = AC.liveLocks (par E S hn) n.ac.locks n.fg.toFrame t)
    (hl : Node.LockState.locks m'.locks = oldLocks m j)
    (results : ∀ i, (T - 2) / 4 ≤ i + S.k →
      Node.LockState.results m'.locks i = (n'.ac.saved i).map Name.mk) :
    SameLocks c Y η n' T m' ∧ ∀ i L, (i, L) ∈ oldLocks m j →
      OneChain m.known.root L.block ∧
        (L.kind = "fast" ∨ L.kind = "slow" → m.known.root ≤ L.block) := by
  have hg := movesTo_viable hs
  have habove (L₀ : Chain.Lock (Name S rho hn)) (hr : m.known.root ≤ L₀.block) :
      (m.limits.pull L₀ L₀).kind = L₀.kind ∧ ∀ B ∈ n.fg.toFrame.tree, L₀.block = ⟨B.root⟩ →
        (m.limits.pull L₀ L₀).block = ⟨(n.fg.toFrame.viableAncestor B).root⟩ :=
    ⟨ite_eq_left hr, fun B hB e => pull_block hs hg (fun _ _ h => h) hB e fun A hA hAB =>
        iff_of_true (.inr hA) (.inr (e ▸ (hs.le A hA.1 B hB).2 hAB))⟩
  refine ⟨h.moved hs (fun _ => hg) (mv := fun _ L => m.limits.pull L L) hk
    (fun i L' => ?_) (fun l' => ?_)
    (fun _ _ => rfl) (fun _ => habove) (fun _ L₀ hr => pull_passed _ hr) results, ?_⟩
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

include hs hT h hin ht in
/-- **The same blocks conflict with a lock.** Today only the highest lock is asked. -/
theorem conflicts_all {X : TBlock E S hn} (hX : X ∈ n.fg.toFrame.tree) :
    (∀ M ∈ {L | ∃ i, (on = false → i < j) ∧ (i, L) ∈ oldLocks m j},
      OneChain (⟨X.root⟩ : Name S rho hn) M.block) ↔
        ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t X := by
  obtain ⟨h₂, hr⟩ := h.trim hs hT (n' := { n with ac := { n.ac with
    locks := AC.liveLocks (par E S hn) n.ac.locks n.fg.toFrame t } })
    (m' := { m with locks := ⟨Node.LockState.results m.locks, oldLocks m j⟩ })
    ht rfl rfl rfl h.results
  have hchain := hin.live hs t
  have hXr := ((hs.chains ⟨X.root⟩).2 ⟨X, hX, rfl⟩).2
  constructor
  · rintro hM ⟨H, hH, hc⟩
    obtain ⟨hHt, l, hl, e⟩ := (AC.deepest_mem hH).1
    obtain ⟨l₀, hl₀, B, hB, -, he, e₀⟩ := id hl
    have hlj : on = false → l.slot < j := by rw [e₀]; exact fun ho => hin.slot ho l₀ hl₀
    have hle : (T - 1) / 4 ≤ l.expiry := by rw [hT, ← ht, e₀]; exact he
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
    have hMl : (T - 1) / 4 ≤ M.last := by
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

/-- The same when a node counts, without optimistic confirmation. -/
theorem conflicts_iff (hs : Sees S rho hn n.fg.toFrame m.known)
    (h : SameLocks c Y η n (4 * j + 6) m) (hin : LocksIn rho on j n.ac)
    (ht : (par E S hn).slot t = j + 1) (ho : on = false) {X : TBlock E S hn}
    (hX : X ∈ n.fg.toFrame.tree) :
    (∀ M ∈ {L | ∃ i < j, (i, L) ∈ oldLocks m j}, OneChain (⟨X.root⟩ : Name S rho hn) M.block) ↔
      ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t X := by
  rw [← conflicts_all hs (by omega) h hin ht hX]
  exact forall_congr' fun M => imp_congr_left (exists_congr fun i =>
    and_congr_left fun _ => ⟨fun h _ => h, fun h => h ho⟩)

include hs hT h ht in
/-- **A new fast lock gets the same expiry.** -/
theorem expiry_eq (j' : Nat) : addsUp S.k S.c j' {L | ∃ i < j', (i, L) ∈ oldLocks m j} =
    AC.fastExpiry (par E S hn) n.ac.locks n.fg.toFrame t j' := by
  obtain ⟨h₂, hr⟩ := h.trim hs hT (n' := { n with ac := { n.ac with
    locks := AC.liveLocks (par E S hn) n.ac.locks n.fg.toFrame t } })
    (m' := { m with locks := ⟨Node.LockState.results m.locks, oldLocks m j⟩ })
    ht rfl rfl rfl h.results
  have key : {e | ∃ L ∈ {L | ∃ i < j', (i, L) ∈ oldLocks m j}, L.kind = "fast" ∧ e = L.last} =
      {e | ∃ l ∈ AC.liveLocks (par E S hn) n.ac.locks n.fg.toFrame t, l.fast = true ∧
        l.slot < j' ∧ e = l.expiry} := by
    ext e
    constructor
    · rintro ⟨M, ⟨i, hi, hM⟩, hk, rfl⟩
      have hMl : (T - 1) / 4 ≤ M.last := by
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

include hs hT h in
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
/-- Without optimistic confirmation, what lies below all results of the last `k` slots conflicts
with no live lock: each was written in one of these slots, at or below its result. -/
theorem slow_free (ho : on = false) {B : TBlock E S hn} (hB : Slow n.ac n.fg.toFrame j B) :
    ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t B := by
  rintro ⟨H, hH, hc⟩
  obtain ⟨hHt, _, ⟨l, hl, X, hX, e, he, rfl⟩, e'⟩ := (AC.deepest_mem hH).1
  have h1 := hin.slot ho l hl
  have h2 := hin.expiry l hl
  have h3 : j + 1 ≤ l.expiry := ht.symm.trans_le he
  obtain ⟨Z, hZ, hz, hBZ⟩ := hB l.slot (by omega) (by omega)
  have hXZ := (hs.le X hX Z hZ).1 (by rw [e]; exact hin.below ho l hl _ hz)
  have hv := ((movesTo_viable hs).back X hX).1
  obtain rfl := hs.ok.coherent.1 (AC.mem_of_anc hv hX) hHt e'
  exact hc (Goldilocks.Anc.total hs.ok.coherent hBZ (hv.trans hXZ))

/-- The blocks on which today's node can write a lock for a result `C`. -/
abbrev Path (n : NodeState (goldilocksNode (par E S hn))) (t : Time) (C : TBlock E S hn) :
    Set (TBlock E S hn) := {B | B ∈ AC.confirmationPath (par E S hn) n.fg.toFrame C ∧
      ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t B}

/-- What a node here writes down for a result. -/
abbrev noteOf (m : TodayCalls.State (protocol S rho hn c Y η on)) (j : Nat) (C : TBlock E S hn) :
    Note V (Name S rho hn) := ⟨(countLook m j).resolved, (countLook m j).all, some ⟨C.root⟩⟩

omit [Ordered S rho hn] [DecidableEq V] in
private theorem chain_path (hΦ : FrameOK n.fg.toFrame) {C : TBlock E S hn}
    {p q : TBlock E S hn → Prop} :
    ∀ B ∈ {B | (B ∈ AC.confirmationPath (par E S hn) n.fg.toFrame C ∧ q B) ∧ p B},
      ∀ B' ∈ {B | (B ∈ AC.confirmationPath (par E S hn) n.fg.toFrame C ∧ q B) ∧ p B},
        Goldilocks.Compatible n.fg.toFrame.tree B B' :=
  fun _ h _ h' => Goldilocks.Anc.total hΦ.coherent h.1.1.2.2 h'.1.1.2.2

/-- What a node here writes after slot `j`, before it moves these locks. -/
@[expose] def written (m : TodayCalls.State (protocol S rho hn c Y η on)) (j : Nat)
    (note : Note V (Name S rho hn)) : Set (Chain.Lock (Name S rho hn)) :=
  (Today.locks (fun _ A => A.ncard) (fun s => ↑((today S rho c Y η).committee s))
    S.k S.c).writes j (Node.LockState.past m.locks j note) {L | ∃ i < j, (i, L) ∈ oldLocks m j}

/-- Conflicts with no lock that the node holds. -/
abbrev Fits (m : TodayCalls.State (protocol S rho hn c Y η on)) (j : Nat) (X : Name S rho hn) :
    Prop := ∀ x ∈ oldLocks m j, OneChain X x.2.block

/-- **The new locks of a node here** after slot `j`, before it stores them. With optimistic
confirmation they go back to where no lock is against them. -/
@[expose] noncomputable def newHere : {on : Bool} →
    (m : TodayCalls.State (protocol S rho hn c Y η on)) → Nat → Note V (Name S rho hn) →
      Set (Chain.Lock (Name S rho hn))
  | false, m, j, note => written m j note
  | true, m, j, note => {L ∈ Lock.backTo (Fits m j) '' written m j note | L.block ≠ ⊥}

theorem highestUpTo_le {B : Type} [PartialOrder B] [OrderBot B] (p : B → Prop) (X : B) :
    highestUpTo p X ≤ X := by
  unfold highestUpTo
  split_ifs with hex
  · exact hex.choose_spec.1.1
  · exact bot_le

theorem highestUpTo_spec {B : Type} [PartialOrder B] [OrderBot B] {p : B → Prop} {X : B}
    (h : highestUpTo p X ≠ ⊥) :
    p (highestUpTo p X) ∧ ∀ Y ≤ X, p Y → Y ≤ highestUpTo p X := by
  unfold highestUpTo at h ⊢
  split_ifs at h ⊢ with hex
  · exact ⟨hex.choose_spec.1.2, fun Y h1 h2 => hex.choose_spec.2 ⟨h1, h2⟩⟩
  · exact absurd rfl h

include hs hT h hin ht in
/-- With optimistic confirmation, all locks are asked, as today. -/
theorem fits_iff (ho : on = true) {X : TBlock E S hn} (hX : X ∈ n.fg.toFrame.tree) :
    Fits m j ⟨X.root⟩ ↔ ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t X := by
  rw [← conflicts_all hs hT h hin ht hX]
  exact ⟨fun h L ⟨i, _, hL⟩ => h (i, L) hL,
    fun h x hx => h x.2 ⟨x.1, fun h' => absurd (ho.symm.trans h') nofun, hx⟩⟩

include hs hT h hin ht in
/-- **The new slow locks lock the same.** -/
theorem slow_same (hsv : SavedIn m.known n.ac) (h2 : 2 ≤ S.k) {C : TBlock E S hn}
    (hC : C ∈ n.fg.toFrame.tree) (C₀ : Name S rho hn) (hb : C₀ ≠ ⊥) (hr : m.known.root ≤ C₀) :
    (∃ L ∈ newHere m j (noteOf m j C), L.kind = "slow" ∧ C₀ ≤ L.block) ↔
      ∃ B, AC.deepest n.fg.toFrame {B | B ∈ Path n t C ∧ Slow n.ac n.fg.toFrame j B} = some B ∧
        C₀ ≤ ⟨B.root⟩ := by
  have hself : (Node.LockState.past m.locks j (noteOf m j C) j le_rfl).result = some ⟨C.root⟩ :=
    congrArg Note.result (ite_eq_left rfl)
  -- a block that a slow lock here can be on, and that may be locked today
  have key (hC₀ : (Node.LockState.past m.locks j (noteOf m j C)).Rests S.k C₀)
      (hfree : ∀ B ∈ n.fg.toFrame.tree, C₀ = ⟨B.root⟩ → Slow n.ac n.fg.toFrame j B →
        ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t B) :
      ∃ B, AC.deepest n.fg.toFrame {B | B ∈ Path n t C ∧ Slow n.ac n.fg.toFrame j B} = some B ∧
        C₀ ≤ ⟨B.root⟩ := by
    obtain ⟨R, hR', hL⟩ := hC₀.2 j le_rfl (by omega)
    rw [hself] at hR'
    cases hR'
    obtain ⟨B, hB, e⟩ := hs.below hC hr hL
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = C₀ := Name.ext e
    obtain ⟨h1, h3⟩ := (rests_iff hs hT h hsv h2 hC hB (note := noteOf m j C) rfl).1 hC₀
    have hBS : B ∈ {B | B ∈ Path n t C ∧ Slow n.ac n.fg.toFrame j B} :=
      ⟨⟨⟨hB, fun e => hb (Name.ext e), h3⟩, hfree B hB rfl h1⟩, h1⟩
    obtain ⟨D, hD⟩ := AC.exists_deepest hs.ok (fun _ h => h.1.1.1) ⟨B, hBS⟩
    exact ⟨D, hD, (hs.le B hB D (AC.deepest_mem hD).1.1.1.1).2
      (AC.anc_deepest hs.ok (fun _ h => h.1.1.1) (chain_path hs.ok) hD B hBS)⟩
  have hrest {X : Name S rho hn} (hX : C₀ ≤ X)
      (h : (Node.LockState.past m.locks j (noteOf m j C)).Rests S.k X) :
      (Node.LockState.past m.locks j (noteOf m j C)).Rests S.k C₀ :=
    ⟨h.1, fun i hi hlt => (h.2 i hi hlt).imp fun R h => ⟨h.1, hX.trans h.2⟩⟩
  cases on with
  | false =>
    constructor
    · rintro ⟨L, hL | hL, hk, hCL⟩
      · exact key (hrest hCL hL.2.1) fun B _ _ => slow_free hs hin ht rfl
      · exact absurd (hk.symm.trans hL.1) (by decide)
    · rintro ⟨B, hB, hCB⟩
      obtain ⟨⟨⟨hBt, -, hBC⟩, -⟩, hBs⟩ := (AC.deepest_mem hB).1
      exact ⟨⟨"slow", ⟨B.root⟩, j + S.k⟩, .inl ⟨rfl, (rests_iff hs hT h hsv h2 hC hBt
        (note := noteOf m j C) rfl).2 ⟨hBs, hBC⟩, rfl⟩, rfl, hCB⟩
  | true =>
    constructor
    · rintro ⟨_, ⟨⟨L, hL | hL, rfl⟩, hne⟩, hk, hCL⟩
      · refine key (hrest (hCL.trans (highestUpTo_le _ _)) hL.2.1) fun B hB e _ => ?_
        refine (fits_iff hs hT h hin ht rfl hB).1 fun x hx => ?_
        obtain ⟨R, hR', hLR⟩ := hL.2.1.2 j le_rfl (by omega)
        rw [hself] at hR'
        cases hR'
        have hCc := (hs.chains ⟨C.root⟩).2 ⟨C, hC, rfl⟩
        have hZ := hs.down _ hCc.1 _ ((highestUpTo_le (Fits m j) L.block).trans hLR)
        rw [← e]
        rcases (highestUpTo_spec hne).1 x hx with h' | h'
        · exact .inl (hCL.trans h')
        · exact hs.total _ hZ _ hCL _ h'
      · exact absurd (hk.symm.trans hL.1) (by decide)
    · rintro ⟨B, hB, hCB⟩
      obtain ⟨⟨⟨hBt, hBne, hBC⟩, hBf⟩, hBs⟩ := (AC.deepest_mem hB).1
      have hf := (fits_iff hs hT h hin ht rfl hBt).2 hBf
      have e : highestUpTo (Fits m j) (⟨B.root⟩ : Name S rho hn) = ⟨B.root⟩ :=
        highestUpTo_is le_rfl hf fun _ h _ => h
      refine ⟨⟨"slow", ⟨B.root⟩, j + S.k⟩, ⟨⟨⟨"slow", ⟨B.root⟩, j + S.k⟩, .inl ⟨rfl,
        (rests_iff hs hT h hsv h2 hC hBt (note := noteOf m j C) rfl).2 ⟨hBs, hBC⟩, rfl⟩, ?_⟩,
          fun e => hBne (congrArg Name.root e)⟩, rfl, hCB⟩
      exact congrArg (fun b => (⟨"slow", b, j + S.k⟩ : Chain.Lock (Name S rho hn))) e

include hs in
/-- A fast lock is on the deepest block with half support, whatever is asked of it besides. -/
theorem fast_is (hv : SameView j (countLook m j) (countView n.ac n.fg.toFrame j))
    (hcom : (par E S hn).committeeSize = ((today S rho c Y η).committee j).card)
    {C : TBlock E S hn} (hC : C ∈ n.fg.toFrame.tree) {H : Set (Chain.Lock (Name S rho hn))}
    {fit : TBlock E S hn → Prop} (hfit : ∀ B ∈ n.fg.toFrame.tree,
      (∀ M ∈ H, OneChain (⟨B.root⟩ : Name S rho hn) M.block) ↔ fit B)
    (L : Chain.Lock (Name S rho hn)) (hr : m.known.root ≤ L.block) :
    L ∈ fastLocks (fun _ A => A.ncard) (fun s => ↑((today S rho c Y η).committee s))
        (addsUp S.k S.c) j (Node.LockState.past m.locks j (noteOf m j C)) H ↔
      L.kind = "fast" ∧ ∃ B, AC.deepest n.fg.toFrame {B | (B ∈ AC.confirmationPath (par E S hn)
        n.fg.toFrame C ∧ fit B) ∧ AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} = some B ∧
          L.block = ⟨B.root⟩ ∧ L.last = addsUp S.k S.c j H := by
  have hself : Node.LockState.past m.locks j (noteOf m j C) j le_rfl = noteOf m j C :=
    ite_eq_left rfl
  have hCc := (hs.chains ⟨C.root⟩).2 ⟨C, hC, rfl⟩
  -- the same blocks have half support, and conflict with no lock
  have key {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) (hne : (⟨B.root⟩ : Name S rho hn) ≠ ⊥) :
      (⟨B.root⟩ : Name S rho hn) ∈ {X ∈ HalfSupport (fun _ A => A.ncard)
          (fun s => ↑((today S rho c Y η).committee s)) j
            (Node.LockState.past m.locks j (noteOf m j C) j le_rfl) |
          ∀ M ∈ H, OneChain X M.block} ↔
        B ∈ {B | (B ∈ AC.confirmationPath (par E S hn) n.fg.toFrame C ∧ fit B) ∧
          AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} := by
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
    have h3 := hfit B hB
    constructor
    · rintro ⟨⟨a, b⟩, d⟩
      exact ⟨⟨⟨hB, fun e => hne (Name.ext e), h1.1 a⟩, h3.1 d⟩, h2.1 b⟩
    · rintro ⟨⟨⟨-, -, a⟩, d⟩, b⟩
      exact ⟨⟨h1.2 a, h2.2 b⟩, h3.2 d⟩
  have hsub : {B | (B ∈ AC.confirmationPath (par E S hn) n.fg.toFrame C ∧ fit B) ∧
      AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} ⊆ n.fg.toFrame.tree := fun _ h => h.1.1.1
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
      (AC.anc_deepest hs.ok hsub (chain_path hs.ok) hD B hBS)) (hmax ((key hDt ?_).2 hDS)), hx⟩
    exact fun e => hDS.1.1.2.1 (congrArg Name.root e)
  · rintro ⟨hk, D, hD, e, hx⟩
    have hDS := (AC.deepest_mem hD).1
    have hDt := hsub hDS
    have hDne : (⟨D.root⟩ : Name S rho hn) ≠ ⊥ :=
      fun e => hDS.1.1.2.1 (congrArg Name.root e)
    refine ⟨hk, e ▸ hDne, hx, e ▸ (key hDt hDne).2 hDS, fun X hX => ?_⟩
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

include hs in
/-- What lies below a block with half support has it too. -/
theorem fastTest_down (hv : SameView j (countLook m j) (countView n.ac n.fg.toFrame j))
    {A B : TBlock E S hn} (hA : A ∈ n.fg.toFrame.tree) (hB : B ∈ n.fg.toFrame.tree)
    (hAB : n.fg.toFrame.Anc A B) (h : AC.FastTest (par E S hn) n.ac n.fg.toFrame j B) :
    AC.FastTest (par E S hn) n.ac n.fg.toFrame j A := by
  refine h.trans (Nat.mul_le_mul_left 2 ?_)
  rw [← support_card hs hv hB, ← support_card hs hv hA]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro x ⟨⟨X, hX, hBX⟩, h2⟩
  exact ⟨⟨X, hX, ((hs.le A hA B hB).2 hAB).trans hBX⟩, h2⟩

include hs hT h hin ht in
/-- **The new fast lock is the same.** With optimistic confirmation today's node takes the deepest
block with half support that no lock is against. Here the lock is first on the deepest one that no
lock of an earlier slot is against, and then goes back. -/
theorem fast_same (hv : SameView j (countLook m j) (countView n.ac n.fg.toFrame j))
    (hcom : (par E S hn).committeeSize = ((today S rho c Y η).committee j).card)
    {C : TBlock E S hn} (hC : C ∈ n.fg.toFrame.tree) (L : Chain.Lock (Name S rho hn))
    (hr : m.known.root ≤ L.block) :
    L ∈ newHere m j (noteOf m j C) ∧ L.kind = "fast" ↔
      L.kind = "fast" ∧ ∃ B, AC.deepest n.fg.toFrame {B | B ∈ Path n t C ∧
        AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} = some B ∧ L.block = ⟨B.root⟩ ∧
          L.last = AC.fastExpiry (par E S hn) n.ac.locks n.fg.toFrame t j := by
  have hex := expiry_eq hs hT h ht j
  have hsub : {B | B ∈ Path n t C ∧ AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} ⊆
      n.fg.toFrame.tree := fun _ h => h.1.1.1
  cases on with
  | false =>
    have := fast_is hs hv hcom hC (H := {L | ∃ i < j, (i, L) ∈ oldLocks m j})
      (fit := fun B => ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t B)
      (fun B hB => (conflicts_all hs hT h hin ht hB).symm.trans (forall_congr' fun M =>
        imp_congr_left (exists_congr fun i => and_congr_left fun _ =>
          ⟨fun h => h rfl, fun h _ => h⟩)) |>.symm) L hr
    rw [hex] at this
    refine Iff.trans ⟨?_, fun h => ⟨.inr h, h.1⟩⟩ this
    rintro ⟨hL | hL, hk⟩
    · exact absurd (hk.symm.trans hL.1) (by decide)
    · exact hL
  | true =>
    -- the lock before it goes back
    have hF (L' : Chain.Lock (Name S rho hn)) (hr' : m.known.root ≤ L'.block) :=
      fast_is hs hv hcom hC (H := {L | ∃ i < j, (i, L) ∈ oldLocks m j})
        (fit := fun B => ∀ M ∈ {L | ∃ i < j, (i, L) ∈ oldLocks m j},
          OneChain (⟨B.root⟩ : Name S rho hn) M.block) (fun _ _ => Iff.rfl) L' hr'
    have hsub' : {B | (B ∈ AC.confirmationPath (par E S hn) n.fg.toFrame C ∧
        ∀ M ∈ {L | ∃ i < j, (i, L) ∈ oldLocks m j}, OneChain (⟨B.root⟩ : Name S rho hn) M.block) ∧
          AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} ⊆ n.fg.toFrame.tree :=
      fun _ h => h.1.1.1
    have hfits {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) := fits_iff hs hT h hin ht rfl hB
    have hmem {B : TBlock E S hn}
        (hB : B ∈ {B | B ∈ Path n t C ∧ AC.FastTest (par E S hn) n.ac n.fg.toFrame j B}) :
        B ∈ {B | (B ∈ AC.confirmationPath (par E S hn) n.fg.toFrame C ∧
          ∀ M ∈ {L | ∃ i < j, (i, L) ∈ oldLocks m j},
            OneChain (⟨B.root⟩ : Name S rho hn) M.block) ∧
              AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} :=
      ⟨⟨hB.1.1, fun M ⟨i, _, hM⟩ => (hfits (hsub hB)).2 hB.1.2 (i, M) hM⟩, hB.2⟩
    constructor
    · rintro ⟨⟨⟨L', hL' | hL', rfl⟩, hne⟩, hk⟩
      · exact absurd (hk.symm.trans hL'.1) (by decide)
      have hle := highestUpTo_le (Fits m j) L'.block
      obtain ⟨-, F, hF, e, hx⟩ := (hF L' (hr.trans hle)).1 hL'
      obtain ⟨hFS, -⟩ := AC.deepest_mem hF
      have hFt := hsub' hFS
      obtain ⟨hZ, hZmax⟩ := highestUpTo_spec hne
      obtain ⟨B, hB, eB⟩ := hs.below hFt hr (e ▸ hle)
      have eB : (⟨B.root⟩ : Name S rho hn) = highestUpTo (Fits m j) L'.block := Name.ext eB
      have hBF : n.fg.toFrame.Anc B F := (hs.le B hB F hFt).1 (by rw [eB, ← e]; exact hle)
      have hBS : B ∈ {B | B ∈ Path n t C ∧ AC.FastTest (par E S hn) n.ac n.fg.toFrame j B} :=
        ⟨⟨⟨hB, fun h => hne (eB.symm.trans (Name.ext h)), hBF.trans hFS.1.1.2.2⟩,
          (hfits hB).1 (eB ▸ hZ)⟩, fastTest_down hs hv hB hFt hBF hFS.2⟩
      obtain ⟨D, hD⟩ := AC.exists_deepest hs.ok hsub ⟨B, hBS⟩
      have hDS := (AC.deepest_mem hD).1
      have hDt := hsub hDS
      refine ⟨hk, D, hD, le_antisymm ?_ (hZmax _ ?_ ((hfits hDt).2 hDS.1.2)), hx.trans hex⟩
      · exact eB.symm.le.trans <| (hs.le B hB D hDt).2
          (AC.anc_deepest hs.ok hsub (chain_path hs.ok) hD B hBS)
      · exact e ▸ (hs.le D hDt F hFt).2
          (AC.anc_deepest hs.ok hsub' (chain_path hs.ok) hF D (hmem hDS))
    · rintro ⟨hk, D, hD, e, hx⟩
      refine ⟨?_, hk⟩
      have hDS := (AC.deepest_mem hD).1
      have hDt := hsub hDS
      obtain ⟨F, hF'⟩ := AC.exists_deepest hs.ok hsub' ⟨D, hmem hDS⟩
      have hFS := (AC.deepest_mem hF').1
      have hFt := hsub' hFS
      have hDF := AC.anc_deepest hs.ok hsub' (chain_path hs.ok) hF' D (hmem hDS)
      have hFr := (hs.chains ⟨F.root⟩).2 ⟨F, hFt, rfl⟩
      have eD : highestUpTo (Fits m j) (⟨F.root⟩ : Name S rho hn) = ⟨D.root⟩ := by
        refine highestUpTo_is ((hs.le D hDt F hFt).2 hDF) ((hfits hDt).2 hDS.1.2) fun X hX hf => ?_
        rcases hs.total _ hFr.1 _ hFr.2 X hX with h' | h'
        · by_cases hb : X = ⊥
          · exact hb ▸ bot_le
          obtain ⟨B, hB, eB⟩ := hs.below hFt h' hX
          obtain rfl : (⟨B.root⟩ : Name S rho hn) = X := Name.ext eB
          have hBF := (hs.le B hB F hFt).1 hX
          exact (hs.le B hB D hDt).2 (AC.anc_deepest hs.ok hsub (chain_path hs.ok) hD B
            ⟨⟨⟨hB, fun e => hb (Name.ext e), hBF.trans hFS.1.1.2.2⟩, (hfits hB).1 hf⟩,
              fastTest_down hs hv hB hFt hBF hFS.2⟩)
        · exact h'.trans ((hs.chains _).2 ⟨D, hDt, rfl⟩).2
      obtain ⟨k, b, x⟩ := L
      obtain rfl : k = "fast" := hk
      obtain rfl : b = ⟨D.root⟩ := e
      refine ⟨⟨⟨"fast", ⟨F.root⟩, x⟩, .inr ((hF ⟨"fast", ⟨F.root⟩, x⟩ hFr.2).2
        ⟨rfl, F, hF', rfl, hx.trans hex.symm⟩), ?_⟩, fun e => hDS.1.1.2.1 (congrArg Name.root e)⟩
      exact congrArg (fun b => (⟨"fast", b, x⟩ : Chain.Lock (Name S rho hn))) eD

/-- **What is known of the new locks here**: they rest on the result. -/
theorem newHere_mem {note : Note V (Name S rho hn)} (h2 : 2 ≤ S.k)
    {L : Chain.Lock (Name S rho hn)} (hL : L ∈ newHere m j note) :
    (L.kind = "fast" ∨ L.kind = "slow" ∧ L.last = j + S.k) ∧
      ∃ R, note.result = some R ∧ L.block ≤ R := by
  have key : ∀ L ∈ written m j note, (L.kind = "fast" ∨ L.kind = "slow" ∧ L.last = j + S.k) ∧
      ∃ R, note.result = some R ∧ L.block ≤ R := by
    have hself : Node.LockState.past m.locks j note j le_rfl = note := ite_eq_left rfl
    rintro L (hL | hL)
    · refine ⟨.inr ⟨hL.1, hL.2.2⟩, ?_⟩
      have := hL.2.1.2 j le_rfl (by omega)
      rwa [hself] at this
    · refine ⟨.inl hL.1, ?_⟩
      have := hL.2.2.2.1.1.1
      rwa [hself] at this
  cases on with
  | false => exact key L hL
  | true =>
    obtain ⟨⟨L, hL, rfl⟩, -⟩ := hL
    obtain ⟨h1, R, hR, hle⟩ := key L hL
    exact ⟨h1, R, hR, (highestUpTo_le _ _).trans hle⟩

theorem newHere_last {note : Note V (Name S rho hn)} {L : Chain.Lock (Name S rho hn)}
    (hL : L ∈ newHere m j note) (hk : L.kind = "fast") :
    L.last = addsUp S.k S.c j {L | ∃ i < j, (i, L) ∈ oldLocks m j} := by
  have key : ∀ L ∈ written m j note, L.kind = "fast" →
      L.last = addsUp S.k S.c j {L | ∃ i < j, (i, L) ∈ oldLocks m j} := by
    rintro L (hL | hL) hk
    · exact absurd (hk.symm.trans hL.1) (by decide)
    · exact hL.2.2.1
  cases on with
  | false => exact key L hL hk
  | true =>
    obtain ⟨⟨L, hL, rfl⟩, -⟩ := hL
    exact key L hL hk

/-- The locks of a node here with those that it writes, before it trims them. -/
@[expose] def withNew (m : TodayCalls.State (protocol S rho hn c Y η on)) (j : Nat)
    (note : Note V (Name S rho hn)) : Set (Nat × Chain.Lock (Name S rho hn)) :=
  {x ∈ Node.LockState.locks m.locks | j < x.2.last} ∪ {x | x.1 = j ∧ x.2 ∈ newHere m j note}

/-- The locks that the check of `Optimistic/Nodes` asks are those that a count keeps. -/
theorem live_eq (m : TodayCalls.State (protocol S rho hn c Y η true)) (j : Nat) :
    Optimistic.live m.locks m.limits (j + 1) = oldLocks m j := by
  ext ⟨i, L'⟩
  constructor
  · rintro ⟨L, hL, hx, e⟩
    exact ⟨(i, L), ⟨hL, hx⟩, Prod.ext rfl e.symm⟩
  · rintro ⟨⟨i, L⟩, ⟨hL, hx⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨L, hL, hx, rfl⟩

private theorem write_results (note : Note V (Name S rho hn)) :
    Node.LockState.results ((protocol S rho hn c Y η on).keeper.write m.locks m.limits j note) =
      fun i => if i = j then note.result else if j < i + S.k then
        Node.LockState.results m.locks i else none := by
  cases on <;> rfl

/-- Without a result a node here writes no lock. -/
private theorem write_none (h2 : 2 ≤ S.k) {note : Note V (Name S rho hn)}
    (hn' : note.result = none) (i : Nat) (L : Chain.Lock (Name S rho hn)) :
    (i, L) ∈ Node.LockState.locks ((protocol S rho hn c Y η on).keeper.write m.locks m.limits j
      note) ↔ (i, L) ∈ Node.LockState.locks m.locks ∧ (on = false → j < L.last) := by
  cases on with
  | false =>
    have : Node.LockState.locks ((protocol S rho hn c Y η false).keeper.write m.locks m.limits j
      note) = withNew m j note := ite_eq_left hn'
    rw [this]
    refine ⟨fun hL => hL.elim (fun h => ⟨h.1, fun _ => h.2⟩) fun h => ?_,
      fun h => .inl ⟨h.1, h.2 rfl⟩⟩
    obtain ⟨R, hR, -⟩ := (newHere_mem h2 h.2).2
    exact absurd (hn'.symm.trans hR) nofun
  | true =>
    have : Node.LockState.locks ((protocol S rho hn c Y η true).keeper.write m.locks m.limits j
      note) = Node.LockState.locks m.locks := ite_eq_left hn'
    rw [this]
    exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩

private theorem write_some {note : Note V (Name S rho hn)} (hn' : note.result ≠ none) :
    Node.LockState.locks ((protocol S rho hn c Y η on).keeper.write m.locks m.limits j note) =
      (fun x => (x.1, m.limits.pull x.2 x.2)) '' withNew m j note := by
  cases on with
  | false => exact ite_eq_right hn'
  | true =>
    refine (ite_eq_right hn').trans ?_
    rw [live_eq, withNew, Set.image_union]
    refine congrArg (oldLocks m j ∪ ·) (Set.ext fun ⟨i, L'⟩ => ?_)
    constructor
    · rintro ⟨rfl, L, hL, e⟩
      exact ⟨(i, L), ⟨rfl, hL⟩, Prod.ext rfl e.symm⟩
    · rintro ⟨⟨i, L⟩, ⟨rfl, hL⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨rfl, L, hL, rfl⟩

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

/-- **What is known of today's locks stays true when it writes new ones**, if these lie on one
chain, and none conflicts with a live lock. -/
theorem LocksIn.added {Φ : TFrame E S hn} {K : Known (Name S rho hn)} (hs : Sees S rho hn Φ K)
    {A A' : AC.ACState (par E S hn).n} (hin : LocksIn rho on j A) {N : Set AC.Lock}
    (hN : ∀ l ∈ N, l.expiry ≤ l.slot + S.k ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧
      ¬ AC.conflictsWithLock (par E S hn) A.locks Φ t B)
    (hNN : ∀ l ∈ N, ∀ l' ∈ N, OneChain (⟨l.block⟩ : Name S rho hn) ⟨l'.block⟩)
    (hA : A'.locks = AC.liveLocks (par E S hn) (A.locks ∪ N) Φ t) {j' : Nat} (hj : j ≤ j')
    (hslot : on = false → ∀ l ∈ N, l.slot < j')
    (hbelow : on = false → ∀ l ∈ N, ∀ R, A'.saved l.slot = some R →
      (⟨l.block⟩ : Name S rho hn) ≤ ⟨R⟩)
    (hsaved : on = false → ∀ l ∈ A.locks, A'.saved l.slot = A.saved l.slot) :
    LocksIn rho on j' A' := by
  have hg := movesTo_viable hs
  have hle {B : TBlock E S hn} (hB : B ∈ Φ.tree) :
      (⟨(Φ.viableAncestor B).root⟩ : Name S rho hn) ≤ ⟨B.root⟩ :=
    (hs.le _ (AC.mem_of_anc (hg.back B hB).1 hB) B hB).2 (hg.back B hB).1
  -- where each lock comes from
  have hmem : ∀ l' ∈ A'.locks, ∃ l, ∃ B ∈ Φ.tree, B.root = l.block ∧
      l' = { l with block := (Φ.viableAncestor B).root } ∧ (l ∈ A.locks ∧ Φ.viableAncestor B ∈
        AC.liveLockBlocks (par E S hn) A.locks Φ t ∨
          l ∈ N ∧ ¬ AC.conflictsWithLock (par E S hn) A.locks Φ t B) := by
    intro l' hl'
    rw [hA] at hl'
    obtain ⟨l, hl, B, hB, e, he, rfl⟩ := hl'
    refine ⟨l, B, hB, e, rfl, hl.imp (fun hl => ⟨hl, ?_⟩) fun hl => ⟨hl, ?_⟩⟩
    · exact ⟨AC.mem_of_anc (hg.back B hB).1 hB, _, ⟨l, hl, B, hB, e, he, rfl⟩, rfl⟩
    · obtain ⟨-, B', hB', e', h⟩ := hN l hl
      exact hs.ok.coherent.1 hB' hB (e'.trans e.symm) ▸ h
  -- a new lock and an old one: neither conflicts with the highest live lock
  have mixed {B B' : TBlock E S hn} (hB' : B' ∈ Φ.tree)
      (hl : Φ.viableAncestor B ∈ AC.liveLockBlocks (par E S hn) A.locks Φ t)
      (hP : ¬ AC.conflictsWithLock (par E S hn) A.locks Φ t B') :
      OneChain (⟨(Φ.viableAncestor B).root⟩ : Name S rho hn) ⟨(Φ.viableAncestor B').root⟩ := by
    obtain ⟨H, hH⟩ := AC.exists_deepest hs.ok (fun _ h => h.1) ⟨_, hl⟩
    have hHt := (AC.deepest_mem hH).1.1
    have h1 := (hs.le _ hl.1 H hHt).2
      (AC.anc_deepest hs.ok (fun _ h => h.1) (hin.live hs t) hH _ hl)
    have h3 : Goldilocks.Compatible Φ.tree B' H := by_contra fun hc => hP ⟨H, hH, hc⟩
    rcases (hs.oneChain hB' hHt).2 h3 with h3 | h3
    · exact hs.total _ ((hs.chains ⟨H.root⟩).2 ⟨H, hHt, rfl⟩).1 _ h1 _ ((hle hB').trans h3)
    · exact hs.total _ ((hs.chains ⟨B'.root⟩).2 ⟨B', hB', rfl⟩).1 _ (h1.trans h3) _ (hle hB')
  refine ⟨fun ho l' hl' => ?_, fun l' hl' => ?_, fun ho l' hl' R hR => ?_,
    fun l₁ hl₁ l₂ hl₂ => ?_⟩
  · obtain ⟨l, B, -, -, rfl, ⟨hl, -⟩ | ⟨hl, -⟩⟩ := hmem l' hl'
    · exact (hin.slot ho l hl).trans_le hj
    · exact hslot ho l hl
  · obtain ⟨l, B, -, -, rfl, ⟨hl, -⟩ | ⟨hl, -⟩⟩ := hmem l' hl'
    · exact hin.expiry l hl
    · exact (hN l hl).1
  · obtain ⟨l, B, hB, e, rfl, ⟨hl, -⟩ | ⟨hl, -⟩⟩ := hmem l' hl'
    · exact (hle hB).trans (e ▸ hin.below ho l hl R ((hsaved ho l hl).symm.trans hR))
    · exact (hle hB).trans (e ▸ hbelow ho l hl R hR)
  · obtain ⟨l, B, hB, e, rfl, h3⟩ := hmem l₁ hl₁
    obtain ⟨l', B', hB', e', rfl, h4⟩ := hmem l₂ hl₂
    rcases h3 with ⟨-, h3⟩ | ⟨h3, h3'⟩ <;> rcases h4 with ⟨-, h4⟩ | ⟨h4, h4'⟩
    · exact (hs.oneChain h3.1 h4.1).2 (hin.live hs t _ h3 _ h4)
    · exact mixed hB' h3 h4'
    · exact (mixed hB h4 h3').symm
    · have := hNN l h3 l' h4
      rw [← e, ← e'] at this
      rcases this with h | h
      · exact hs.total _ ((hs.chains ⟨B'.root⟩).2 ⟨B', hB', rfl⟩).1 _ ((hle hB).trans h) _ (hle hB')
      · exact hs.total _ ((hs.chains ⟨B.root⟩).2 ⟨B, hB, rfl⟩).1 _ (hle hB) _ ((hle hB').trans h)

/-- **What is known of today's locks and results stays true** when it counts slot `j`. -/
theorem LocksIn.count {K : Known (Name S rho hn)} (hs : Sees S rho hn n.fg.toFrame K)
    (hin : LocksIn rho on j n.ac) (hsv : SavedIn K n.ac) (t : Time) :
    let A' := AC.updateConfirmation (par E S hn) n.ac n.fg.toFrame t j
    LocksIn rho on (j + 1) A' ∧ SavedIn K A' := by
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
    refine ⟨fun ho l hl => ?_, fun l hl => ?_, fun ho l hl R hR => ?_, ?_⟩
    · exact (hin.slot ho l (hAl ▸ hl)).trans j.lt_succ_self
    · exact hin.expiry l (hAl ▸ hl)
    · have hl := hAl ▸ hl
      exact hin.below ho l hl R ((hold (hslot (hin.slot ho l hl))).symm.trans hR)
    · rw [hAl]
      exact hin.chain
  | some C =>
    have hC := hcon C hG
    rw [hG] at hself
    have hAl : A'.locks = _ := count_locks hG
    have hNL : ∀ l ∈ newLocks n t j C, l.slot = j ∧ l.expiry ≤ j + S.k ∧
        ∃ B ∈ Path n t C, B.root = l.block := by
      rintro l (⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
      · exact ⟨rfl, AC.fastExpiry_le .., B, (AC.deepest_mem hB).1.1, rfl⟩
      · exact ⟨rfl, le_rfl, B, (AC.deepest_mem hB).1.1, rfl⟩
    have hle : ∀ l ∈ newLocks n t j C, (⟨l.block⟩ : Name S rho hn) ≤ ⟨C.root⟩ := by
      intro l hl
      obtain ⟨-, -, B, hB, e⟩ := hNL l hl
      exact e ▸ (hs.le B hB.1.1 C hC).2 hB.1.2.2
    refine hin.added hs (fun l hl => ?_) (fun l hl l' hl' => ?_) hAl j.le_succ (fun _ l hl => ?_)
      (fun _ l hl R hR => ?_) fun ho l hl => hold (hslot (hin.slot ho l hl))
    · obtain ⟨e, he, B, hB, e'⟩ := hNL l hl
      exact ⟨e ▸ he, B, hB.1.1, e', hB.2⟩
    · exact hs.total _ ((hs.chains ⟨C.root⟩).2 ⟨C, hC, rfl⟩).1 _ (hle l hl) _ (hle l' hl')
    · exact (hNL l hl).1.trans_lt j.lt_succ_self
    · rw [(hNL l hl).1, hself] at hR
      cases hR
      exact hle l hl

/-- **Both nodes write the same locks** when they count slot `j`, and save the same result. -/
theorem locks_count (hs : Sees S rho hn n.fg.toFrame m.known)
    (h : SameLocks c Y η n (4 * j + 6) m) (hin : LocksIn rho on j n.ac)
    (ht : (par E S hn).slot t = j + 1) (hsv : SavedIn m.known n.ac)
    (hv : SameView j (countLook m j) (countView n.ac n.fg.toFrame j))
    (hcom : (par E S hn).committeeSize = ((today S rho c Y η).committee j).card) :
    let A' := AC.updateConfirmation (par E S hn) n.ac n.fg.toFrame t j
    SameLocks c Y η { n with ac := A' } (4 * j + 6) (m.count j) ∧ LocksIn rho on (j + 1) A' ∧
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
    rw [hnone] at hres ⊢
    have hmem := write_none (m := m) (j := j)
      (note := ⟨(countLook m j).resolved, (countLook m j).all, none⟩) h2 rfl
    refine ⟨⟨fun i L hr hl hk => ?_, fun i x C₀ hb hr hl => ?_, fun i L hL => ?_,
        fun i hi => (congrFun (write_results _) i).trans (hres i hi)⟩,
      hin.count hs hsv t⟩
    · change _ ↔ _ ∈ A'.locks
      rw [hmem, hAl, h.fast i L hr hl hk]
      exact and_iff_left fun _ => by omega
    · change _ ↔ ∃ D, _ ∧ _ ∈ A'.locks
      rw [hAl, ← h.slow i x C₀ hb hr hl]
      constructor
      · rintro ⟨L, hL, h'⟩
        exact ⟨L, ((hmem i L).1 hL).1, h'⟩
      · rintro ⟨L, hL, h1, h3, h4⟩
        exact ⟨L, (hmem i L).2 ⟨hL, fun _ => by omega⟩, h1, h3, h4⟩
    · exact h.passed i L ((hmem i L).1 hL).1
  | some C =>
    have hC := hcon C hG
    have hAl : A'.locks = _ := count_locks hG
    have hR : resultOf (rho := rho) n j = some ⟨C.root⟩ := by rw [resultOf, hG]; rfl
    rw [hR] at hres ⊢
    rw [hG] at hself
    have hf := fast_same hs hT h hin ht hv hcom hC
    have hsl := slow_same hs hT h hin ht hsv h2 hC
    -- the same locks before they are trimmed
    have h₁ : SameLocks (on := on) c Y η
        { n with ac := { A' with locks := n.ac.locks ∪ newLocks n t j C } } (4 * j + 6)
        { m with locks := ⟨fun i => if i = j then some ⟨C.root⟩ else if j < i + S.k then
          Node.LockState.results m.locks i else none, withNew m j (noteOf m j C)⟩ } := by
      refine ⟨fun i L hr hl hk => ?_, fun i x C₀ hb hr hl => ?_, fun i L hL => ?_, hres⟩
      · refine or_congr ((and_iff_left (show j < L.last by omega)).trans (h.fast i L hr hl hk)) ?_
        constructor
        · rintro ⟨rfl, hL⟩
          obtain ⟨-, B, hB, e, hx⟩ := (hf L hr).1 ⟨hL, hk⟩
          exact .inl ⟨B, hB, by rw [e, hx]⟩
        · rintro (⟨B, hB, e⟩ | ⟨B, hB, e⟩)
          · obtain ⟨e₁, rfl, -, e₂⟩ := AC.Lock.mk.inj e
            exact ⟨rfl, ((hf L hr).2 ⟨hk, B, hB, Name.ext e₁, e₂⟩).1⟩
          · cases (AC.Lock.mk.inj e).2.2.1
      · constructor
        · rintro ⟨L, ⟨hL, -⟩ | ⟨rfl, hL⟩, hk, rfl, hCL⟩
          · obtain ⟨D, hD, hD'⟩ := (h.slow i L.last C₀ hb hr hl).1 ⟨L, hL, hk, rfl, hCL⟩
            exact ⟨D, hD, .inl hD'⟩
          · obtain ⟨B, hB, hCB⟩ := (hsl C₀ hb hr).1 ⟨L, hL, hk, hCL⟩
            rcases (newHere_mem h2 hL).1 with hk' | ⟨-, hx⟩
            · exact absurd (hk.symm.trans hk') (by decide)
            · exact ⟨_, hCB, .inr (.inr ⟨B, hB, by rw [hx]⟩)⟩
        · rintro ⟨D, hCD, hD | ⟨B, hB, e⟩ | ⟨B, hB, e⟩⟩
          · obtain ⟨L, hL, h1, h3, h4⟩ := (h.slow i x C₀ hb hr hl).2 ⟨D, hCD, hD⟩
            exact ⟨L, .inl ⟨hL, show j < L.last by omega⟩, h1, h3, h4⟩
          · cases (AC.Lock.mk.inj e).2.2.1
          · obtain ⟨e₁, rfl, -, rfl⟩ := AC.Lock.mk.inj e
            obtain ⟨L, hL, hk, hCL⟩ := (hsl C₀ hb hr).2 ⟨B, hB, hCD.trans (Name.ext e₁).le⟩
            rcases (newHere_mem h2 hL).1 with hk' | ⟨-, hx⟩
            · exact absurd (hk.symm.trans hk') (by decide)
            · exact ⟨L, .inr ⟨rfl, hL⟩, hk, hx, hCL⟩
      · have hCc := ((hs.chains ⟨C.root⟩).2 ⟨C, hC, rfl⟩).1
        rcases hL with ⟨hL, -⟩ | ⟨rfl, hL⟩
        · exact h.passed i L hL
        · obtain ⟨hk, R, hR', hLR⟩ := newHere_mem h2 hL
          cases hR'
          exact ⟨hk.imp_right fun h => .inl h.1, hs.down _ hCc _ hLR⟩
    have hg := movesTo_viable hs
    refine ⟨h₁.moved hs (fun _ => hg) (mv := fun _ L => m.limits.pull L L) rfl
      (fun i L' => ?_) (fun l' => ?_)
      (fun _ _ => rfl) (fun _ L₀ hr => ⟨ite_eq_left hr, fun B hB e => pull_block hs hg
        (fun _ _ h => h) hB e fun A hA hAB => iff_of_true (.inr hA)
          (.inr (e ▸ (hs.le A hA.1 B hB).2 hAB))⟩) (fun _ L₀ hr => pull_passed _ hr)
        (fun i hi => (congrFun (write_results _) i).trans (hres i hi)),
      hin.count hs hsv t⟩
    · rw [hT, write_some (by simp only [ne_eq, reduceCtorEq, not_false_eq_true])]
      constructor
      · rintro ⟨⟨i, L⟩, hL, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine ⟨L, hL, ?_, rfl⟩
        rcases hL with ⟨-, hL⟩ | ⟨-, hL⟩
        · exact hL
        rcases (newHere_mem h2 hL).1 with hk | ⟨-, hx⟩
        swap
        · have : L.last = j + S.k := hx
          omega
        · have h1 : L.last = _ := (newHere_last hL hk).trans (expiry_eq hs hT h ht j)
          have h3 := AC.le_fastExpiry (par E S hn) n.ac.locks n.fg.toFrame t j hin.expiry
            (by omega)
          omega
      · rintro ⟨L, hL, -, rfl⟩
        exact ⟨(i, L), hL, rfl⟩
    · change l' ∈ A'.locks ↔ _
      rw [hAl, hT, ← ht]
      exact Iff.rfl

end Count

end Consensus.Layers.Slots.TodayRun
end
