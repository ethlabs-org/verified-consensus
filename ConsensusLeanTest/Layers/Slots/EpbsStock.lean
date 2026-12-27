module
public import ConsensusLeanTest.Layers.Combined.TodayEpbsQuick
public import ConsensusLeanTest.Layers.Slots.EpbsLocks
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.Guide
import ConsensusLeanTest.Layers.Check.Move
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

public section

/-! # Today's ePBS node and the level keep the same locks

`Stocked` compares the list of locks of the node with the three sets of the level (`Stock`). Each
rule that writes or moves locks keeps this, on one state of the node:

* `Stocked.live`: when the node stores its locks.
* `Stocked.unlock`: when it votes.
* `Stocked.optimistic`: when it confirms early.
* `Stocked.regular`: when it counts a slot. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs Framed Relation TodayEpbs

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop}
  {sp : Goldilocks.AC.ACParams} {name slot : B → Nat} {who : V ≃ Fin sp.n} {A : State sp.n}
  {Φ : Frame sp.n} {t : Time} {l : Limits (Place onPayload)} {W : Look V (Place onPayload)}
  {D : Declaration sp.n Node} {place : Node → Place onPayload} {committee : Nat → Set V}
  {has has' : Set B} {R R' : Place onPayload} {n k m : Nat} {locks : List EpbsGoldilocks.Lock} {S : Stock (Place onPayload)}

/-! ## The relation -/

/-- The locks of the level that are of slots before `n`, of slot `n`, and of the slot after. -/
@[expose] def part (S : Stock (Place onPayload)) : Ordering → Set (Chain.Lock (Place onPayload))
  | .lt => S.older
  | .eq => S.recent
  | .gt => S.new

/-- **The node and the level hold the same locks**, as far as they can bind in slot `k` or later and
are not below the root `R`. `has` are the blocks of the node. The level can hold more slow locks, below
those of the node. -/
structure Stocked (name : B → Nat) (has : Set B) (R : Place onPayload) (locks : List EpbsGoldilocks.Lock) (n k : Nat) (S : Stock (Place onPayload)) : Prop where
  known : ∀ L ∈ locks, L.slot ≤ n + 1 ∧ ∃ X : Place onPayload, node name X = L.target ∧ X.block ∈ has
  here : ∀ L ∈ locks, k ≤ L.expiry → ∀ X : Place onPayload, node name X = L.target → R ≤ X →
    ∃ M ∈ part S (compare L.slot n), M.block = X ∧ M.last = L.expiry ∧ (L.fast = true → M.kind = "fast")
  there : ∀ o, ∀ M ∈ part S o, R ≤ M.block → ∃ L ∈ locks, ∃ X : Place onPayload, compare L.slot n = o ∧ node name X = L.target ∧ M.block ≤ X ∧
    M.last = L.expiry ∧ (M.kind = "fast" → L.fast = true ∧ M.block = X)
  last : ∀ o, ∀ M ∈ part S o, k ≤ M.last

namespace Stocked

omit [OrderBot B] in
/-- A node learns more, and its root climbs. -/
theorem mono (T : Stocked name has R locks n k S) (h1 : has ⊆ has') (h2 : R ≤ R') : Stocked name has' R' locks n k S where
  known L hL := let ⟨h, X, e, hX⟩ := T.known L hL; ⟨h, X, e, h1 hX⟩
  here L hL hk X e hX := T.here L hL hk X e (h2.trans hX)
  there o M hM hR := T.there o M hM (h2.trans hR)
  last := T.last

omit [OrderBot B] in
theorem init : Stocked name has R [] n k ⟨∅, ∅, ∅⟩ := by
  constructor
  · exact nofun
  · exact nofun
  · intro o M hM; cases o <;> exact hM.elim
  · intro o M hM; cases o <;> exact hM.elim

omit [OrderBot B] in
/-- **The next slot begins**: what the last one confirmed early is recent, and what has expired goes. -/
theorem next (T : Stocked name has R locks (n + 1) k S) (hS : S.new = ∅) (hk : k ≤ m) :
    Stocked name has R locks (n + 1) m ⟨{L ∈ S.older | m ≤ L.last}, {L ∈ S.recent | m ≤ L.last}, ∅⟩ := by
  have sub : ∀ o, ∀ M, M ∈ part (⟨{L ∈ S.older | m ≤ L.last}, {L ∈ S.recent | m ≤ L.last}, ∅⟩ : Stock (Place onPayload)) o ↔ M ∈ part S o ∧ m ≤ M.last := by
    intro o M
    cases o
    · exact Iff.rfl
    · exact Iff.rfl
    · change M ∈ (∅ : Set _) ↔ M ∈ S.new ∧ _
      rw [hS]; simp
  refine ⟨T.known, fun L hL hm X e hX => ?_, fun o M hM hR => T.there o M ((sub o M).1 hM).1 hR, fun o M hM => ((sub o M).1 hM).2⟩
  obtain ⟨M, hM, h1, h2, h3⟩ := T.here L hL (hk.trans hm) X e hX
  exact ⟨M, (sub _ M).2 ⟨hM, h2 ▸ hm⟩, h1, h2, h3⟩

end Stocked

/-! ## When the node stores its locks -/

/-- The blocks of the node that its frame has are those from the root on. -/
@[expose] def InFrame (name : B → Nat) (Φ : Frame sp.n) (has : Set B) (R : Place onPayload) : Prop :=
  ∀ X : Place onPayload, In name Φ X ↔ X.block ∈ has ∧ R ≤ X

variable (h : Sees name slot A.holds A.sampled Φ l) (hi : InFrame name Φ has l.root) (hv : l.root ∈ l.cross)
include h

omit [Finite V] [OrderBot B] in
include hv in
/-- Each lock from the root on has a place that it moves to. -/
theorem moves_to {X : Place onPayload} (hX : l.root ≤ X) : ∃ Y, IsGreatest {C | C ∈ l.cross ∧ C ≤ X} Y :=
  greatest (h.finite.subset fun _ hC => h.cross_in hC.1) ⟨l.root, hv, hX⟩ fun _ hC _ hE => tree h.tree _ _ X hC.2 hE.2

omit [Finite V] in
include hv in
/-- Where the level moves a lock. -/
theorem pull_at {M : Chain.Lock (Place onPayload)} (hM : l.root ≤ (l.pull M M).block) :
    l.root ≤ M.block ∧ ∀ Y, IsGreatest {C | C ∈ l.cross ∧ C ≤ M.block} Y → (l.pull M M).block = Y :=
  ⟨hM.trans (highestUpTo_le _ _), fun _ hY => pull_stored hY⟩

omit h in
theorem pull_fast {M M' : Chain.Lock (Place onPayload)} (hr : l.root ≤ M.block) : (l.pull M M').kind = M'.kind := ite_eq_left hr

omit h [Finite V] [OrderBot B] in
theorem Stocked.part_of (T : Stocked name has R locks n k S) {L : EpbsGoldilocks.Lock} (hL : L ∈ locks) (o : Ordering) (ho : compare L.slot n = o) :
    (o = .lt ↔ L.slot < n) ∧ (o = .eq ↔ L.slot = n) ∧ (o = .gt ↔ L.slot = n + 1) := by
  have := (T.known L hL).1
  subst ho
  refine ⟨Nat.compare_eq_lt, Nat.compare_eq_eq, ?_⟩
  rw [Nat.compare_eq_gt]
  omega

omit [Finite V] in
include hi hv in
/-- **When the node stores its locks**, the level's are where `Limits.store` puts them. -/
theorem Stocked.live (T : Stocked name has l.root A.locks n (sp.slot t) S) : Stocked name has l.root (AC.live sp A Φ t) n (sp.slot t) (S.stored l) := by
  have ps : ∀ o, part (S.stored l) o = l.store (part S o) := fun o => by cases o <;> rfl
  refine ⟨fun L' hL' => ?_, fun L' hL' hk Y e hR => ?_, fun o M' hM' hR => ?_, fun o M' hM' => ?_⟩
  · obtain ⟨L, hL, -, X, Y, -, -, hY, rfl⟩ := (live_iff h).1 hL'
    exact ⟨(T.known L hL).1, Y, rfl, ((hi Y).1 (h.cross_in hY.1.1)).1⟩
  · obtain ⟨L, hL, hs, X, Y', hX, eX, hY, rfl⟩ := (live_iff h).1 hL'
    obtain rfl := h.node_inj e
    have hr := hR.trans hY.1.2
    obtain ⟨M, hM, rfl, h1, h2⟩ := T.here L hL hs X eX hr
    rw [ps]
    exact ⟨_, ⟨M, hM, rfl⟩, pull_stored hY, h1, fun h3 => (pull_fast hr).trans (h2 h3)⟩
  · rw [ps] at hM'
    obtain ⟨M, hM, rfl⟩ := hM'
    obtain ⟨hr, h1⟩ := pull_at h hv hR
    obtain ⟨L, hL, X, ho, eX, h2, h3, h4⟩ := T.there o M hM hr
    obtain ⟨Y, hY⟩ := moves_to h hv hr
    obtain ⟨Y', hY'⟩ := moves_to h hv (hr.trans h2)
    have hX : In name Φ X := (hi X).2 ⟨by
      obtain ⟨-, X', e, hX'⟩ := T.known L hL
      obtain rfl := h.node_inj (e.trans eX.symm)
      exact hX', hr.trans h2⟩
    refine ⟨_, (live_iff h).2 ⟨L, hL, (T.last o M hM).trans h3.le, X, Y', hX, eX, hY', rfl⟩, Y', ho, rfl, ?_, h3, fun h5 => ?_⟩
    · rw [h1 Y hY]
      exact hY'.2 ⟨hY.1.1, hY.1.2.trans h2⟩
    · change (l.pull M M).kind = "fast" at h5
      rw [pull_fast hr] at h5
      obtain ⟨h6, rfl⟩ := h4 h5
      exact ⟨h6, h1 Y' hY'⟩
  · rw [ps] at hM'
    obtain ⟨M, hM, rfl⟩ := hM'
    exact T.last o M hM

/-! ## When it votes -/

variable (v : SameVotes name who Φ W D place) (hc : heard W.all ⊆ committee m) (hs : (committee m).ncard = sp.committeeSize)

/-- What a vote makes of the locks, in any slot. -/
noncomputable abbrev given (l : Limits (Place onPayload)) (committee : Nat → Set V) (m : Nat) (W : Look V (Place onPayload)) (S : Stock (Place onPayload)) : Stock (Place onPayload) :=
  ⟨(fun M => l.pull M (givingUp (fun _ A => A.ncard) committee m W M)) '' S.older, l.store S.recent, l.store S.new⟩

include hi hv v hc hs in
/-- **When the node votes**, the level's locks are where `Stock.voted` puts them. -/
theorem Stocked.unlock (fin : ∀ X : Place onPayload, ({Y | Y ≤ X} : Set (Place onPayload)).Finite)
    (T : Stocked name has l.root A.locks n (sp.slot t) S) : Stocked name has l.root (AC.unlock sp A Φ t D n).locks n (sp.slot t) (given l committee m W S) := by
  -- where a lock ends
  have goes : ∀ o, ∀ M ∈ part S o, l.root ≤ M.block → ∃ M' ∈ part (given l committee m W S) o, M'.last = M.last ∧ (M.kind = "fast" → M'.kind = "fast") ∧
      ∀ Y Z, IsGreatest {C | C ∈ l.cross ∧ C ≤ M.block} Y → (o = .lt ∧ Dest l committee m W Y Z ∨ o ≠ .lt ∧ Z = Y) → M'.block = Z := by
    intro o M hM hr
    cases o
    · exact ⟨_, ⟨M, hM, rfl⟩, rfl, fun h => (pull_fast hr).trans h, fun Y Z hY hZ => pull_given h.tree (fin _) hY (hZ.resolve_right fun h => h.1 rfl).2⟩
    all_goals
      refine ⟨_, ⟨M, hM, rfl⟩, rfl, fun h => (pull_fast hr).trans h, fun Y Z hY hZ => ?_⟩
      obtain ⟨-, rfl⟩ := hZ.resolve_left fun h => by cases h.1
      exact pull_stored hY
  have from' : ∀ o, ∀ M' ∈ part (given l committee m W S) o, ∃ M ∈ part S o, M'.last = M.last ∧ M'.block ≤ M.block ∧ (l.root ≤ M.block → M'.kind = M.kind ∧
      ∀ Y Z, IsGreatest {C | C ∈ l.cross ∧ C ≤ M.block} Y → (o = .lt ∧ Dest l committee m W Y Z ∨ o ≠ .lt ∧ Z = Y) → M'.block = Z) := by
    intro o M' hM'
    cases o <;> obtain ⟨M, hM, rfl⟩ := hM' <;> refine ⟨M, hM, rfl, highestUpTo_le _ _, fun hr => ⟨pull_fast hr, fun Y Z hY hZ => ?_⟩⟩
    · exact pull_given h.tree (fin _) hY (hZ.resolve_right fun h => h.1 rfl).2
    all_goals
      obtain ⟨-, rfl⟩ := hZ.resolve_left fun h => by cases h.1
      exact pull_stored hY
  have side : ∀ {L : EpbsGoldilocks.Lock} {Y Z}, (L.slot < n ∧ Dest l committee m W Y Z ∨ n ≤ L.slot ∧ Z = Y) ↔ (compare L.slot n = .lt ∧ Dest l committee m W Y Z ∨ compare L.slot n ≠ .lt ∧ Z = Y) := by
    intro L Y Z
    rw [ne_eq, Nat.compare_eq_lt, not_lt]
  have low : ∀ {o Y Z}, (o = Ordering.lt ∧ Dest l committee m W Y Z ∨ o ≠ .lt ∧ Z = Y) → Y ∈ l.cross → l.root ≤ Z ∧ Z ≤ Y := by
    rintro o Y Z (⟨-, hZ⟩ | ⟨-, rfl⟩) hY
    · exact ⟨hZ.1.1, hZ.1.2.1⟩
    · exact ⟨hY.1, le_rfl⟩
  have ends : ∀ o, ∀ Y ∈ l.cross, ∃ Z, o = Ordering.lt ∧ Dest l committee m W Y Z ∨ o ≠ .lt ∧ Z = Y := by
    intro o Y hY
    by_cases ho : o = .lt
    · exact let ⟨Z, hZ⟩ := dest_exists (committee := committee) (m := m) (S := W) h (h.cross_in hY); ⟨Z, .inl ⟨ho, hZ⟩⟩
    · exact ⟨Y, .inr ⟨ho, rfl⟩⟩
  refine ⟨fun L' hL' => ?_, fun L' hL' hk Z' e hR => ?_, fun o M' hM' hR => ?_, fun o M' hM' => ?_⟩
  · obtain ⟨L, hL, -, X, Y, Z, -, -, hY, hZ, rfl⟩ := (unlock_iff h v hc hs).1 hL'
    have hZ' := low (side.1 hZ) hY.1.1
    exact ⟨(T.known L hL).1, Z, rfl, ((hi Z).1 (h.cross_in (cross_down hY.1.1 hZ'.1 hZ'.2))).1⟩
  · obtain ⟨L, hL, hs', X, Y, Z, hX, eX, hY, hZ, rfl⟩ := (unlock_iff h v hc hs).1 hL'
    obtain rfl := h.node_inj e
    have hr := hY.1.1.1.trans hY.1.2
    obtain ⟨M, hM, rfl, h1, h2⟩ := T.here L hL hs' X eX hr
    obtain ⟨M', hM', h3, h4, h5⟩ := goes _ M hM hr
    exact ⟨M', hM', h5 Y _ hY (side.1 hZ), h3.trans h1, fun h6 => h4 (h2 h6)⟩
  · obtain ⟨M, hM, h1, h2, h3⟩ := from' o M' hM'
    have hr := hR.trans h2
    obtain ⟨hk, h3⟩ := h3 hr
    obtain ⟨L, hL, X, ho, eX, h4, h5, h6⟩ := T.there o M hM hr
    obtain ⟨Y, hY⟩ := moves_to h hv hr
    obtain ⟨Y', hY'⟩ := moves_to h hv (hr.trans h4)
    obtain ⟨Z, hZ⟩ := ends o Y hY.1.1
    obtain ⟨Z', hZ'⟩ := ends o Y' hY'.1.1
    have hX : In name Φ X := (hi X).2 ⟨by
      obtain ⟨-, X', e, hX'⟩ := T.known L hL
      obtain rfl := h.node_inj (e.trans eX.symm)
      exact hX', hr.trans h4⟩
    have hYY : Y ≤ Y' := hY'.2 ⟨hY.1.1, hY.1.2.trans h4⟩
    refine ⟨_, (unlock_iff h v hc hs).2 ⟨L, hL, (T.last o M hM).trans h5.le, X, Y', Z', hX, eX, hY', side.2 (ho.symm ▸ hZ'), rfl⟩, Z', ho, rfl, ?_, h1.trans h5, fun h7 => ?_⟩
    · rw [h3 Y Z hY hZ]
      rcases hZ with ⟨rfl, hZ⟩ | ⟨h8, rfl⟩
      · exact (hZ'.resolve_right fun h => h.1 rfl).2.2 ⟨hZ.1.1, hZ.1.2.1.trans hYY, hZ.1.2.2⟩
      · obtain ⟨-, rfl⟩ := hZ'.resolve_left fun h => h8 h.1
        exact hYY
    · obtain ⟨h8, rfl⟩ := h6 (hk ▸ h7)
      exact ⟨h8, h3 Y' Z' hY' hZ'⟩
  · obtain ⟨M, hM, h1, -⟩ := from' o M' hM'
    exact (T.last o M hM).trans h1.ge

omit h [Finite V] [OrderBot B] in
theorem part_all {S : Stock (Place onPayload)} {M : Chain.Lock (Place onPayload)} : M ∈ S.all ↔ ∃ o, M ∈ part S o := by
  constructor
  · rintro ((hM | hM) | hM)
    exacts [⟨.lt, hM⟩, ⟨.eq, hM⟩, ⟨.gt, hM⟩]
  · rintro ⟨_ | _ | _, hM⟩
    exacts [.inl (.inl hM), .inl (.inr hM), .inr hM]

include hi v hc hs in
/-- **The walk of a voter starts at the same place**, for any batch of votes. -/
theorem Stocked.start (fin : ∀ X : Place onPayload, ({Y | Y ≤ X} : Set (Place onPayload)).Finite)
    (T : Stocked name has l.root A.locks n (sp.slot t) S) (one : ∀ L ∈ (given l committee m W S).all, ∀ M ∈ (given l committee m W S).all, OneChain L.block M.block) :
    ∃ X, IsGreatest (insert l.root (Chain.Lock.block '' (given l committee m W S).all)) X ∧ In name Φ X ∧
      node name X = AC.anchor sp (AC.unlock sp A Φ t D n) Φ t := by
  have eq : (given l committee m W S).all = (fun M => l.pull M (givingUp (fun _ A => A.ncard) committee m W M)) '' S.older ∪ l.store (S.recent ∪ S.new) := by
    change _ ∪ l.store S.recent ∪ l.store S.new = _
    rw [Set.union_assoc]
    exact congrArg _ (Set.image_union _ _ _).symm
  rw [eq] at one ⊢
  refine anchor_start h v hc hs (batch := n) (old := S.older) (new := S.recent ∪ S.new) ⟨fun L hL hk hr => ?_, fun M hM hr => ?_, fun M hM hr => ?_, fun M _ => fin _⟩ ?_
  · obtain ⟨X, hX⟩ := h.place (onPayload := onPayload) hr
    have hXi : In name Φ X := let ⟨C, hC, e⟩ := hr; ⟨C, hC, e.trans (congrArg Node.root hX.symm)⟩
    obtain ⟨M, hM, rfl, -⟩ := T.here L hL hk X hX (h.root_le hXi)
    refine ⟨M, hX, ?_⟩
    rcases ho : compare L.slot n
    · exact .inl ⟨Nat.compare_eq_lt.1 ho, by rwa [ho] at hM⟩
    · exact .inr ⟨(Nat.compare_eq_eq.1 ho).ge, .inl (by rwa [ho] at hM)⟩
    · exact .inr ⟨(Nat.compare_eq_gt.1 ho).le, .inr (by rwa [ho] at hM)⟩
  · obtain ⟨L, hL, X, ho, eX, h1, h2, -⟩ := T.there .lt M hM hr
    obtain ⟨-, X', e, hX'⟩ := T.known L hL
    obtain rfl := h.node_inj (e.trans eX.symm)
    exact ⟨_, h1, (hi _).2 ⟨hX', hr.trans h1⟩, L, hL, (T.last .lt M hM).trans h2.le, Nat.compare_eq_lt.1 ho, eX⟩
  · obtain ⟨o, ho', hM⟩ : ∃ o, o ≠ .lt ∧ M ∈ part S o := hM.elim (fun h => ⟨.eq, by decide, h⟩) fun h => ⟨.gt, by decide, h⟩
    obtain ⟨L, hL, X, ho, eX, h1, h2, -⟩ := T.there o M hM hr
    obtain ⟨-, X', e, hX'⟩ := T.known L hL
    obtain rfl := h.node_inj (e.trans eX.symm)
    exact ⟨_, h1, (hi _).2 ⟨hX', hr.trans h1⟩, L, hL, (T.last o M hM).trans h2.le, not_lt.1 fun h3 => ho' (ho ▸ Nat.compare_eq_lt.2 h3), eX⟩
  · intro _
    rintro _ ⟨L, hL, rfl⟩ _ ⟨M, hM, rfl⟩ - -
    exact one L hL M hM

include hi in
/-- **The highest live lock is the same.** It is what the node asks before it confirms something. -/
theorem Stocked.anchor (T : Stocked name has l.root A.locks n (sp.slot t) S) (one : ∀ L ∈ (S.stored l).all, ∀ M ∈ (S.stored l).all, OneChain L.block M.block) :
    ∃ X, IsGreatest (insert l.root (Chain.Lock.block '' (S.stored l).all)) X ∧ In name Φ X ∧ node name X = AC.anchor sp A Φ t := by
  have eq : (S.stored l).all = l.store S.all := by
    change l.store S.older ∪ l.store S.recent ∪ l.store S.new = l.store (S.older ∪ S.recent ∪ S.new)
    unfold Limits.store
    rw [Set.image_union, Set.image_union]
  rw [eq] at one ⊢
  refine anchor_stored h ⟨fun L hL hk hr => ?_, nofun, fun M hM hr => ?_, nofun⟩ ?_
  · obtain ⟨X, hX⟩ := h.place (onPayload := onPayload) hr
    have hXi : In name Φ X := let ⟨C, hC, e⟩ := hr; ⟨C, hC, e.trans (congrArg Node.root hX.symm)⟩
    obtain ⟨M, hM, rfl, -⟩ := T.here L hL hk X hX (h.root_le hXi)
    exact ⟨M, hX, .inr ⟨Nat.zero_le _, part_all.2 ⟨_, hM⟩⟩⟩
  · obtain ⟨o, hM⟩ := part_all.1 hM
    obtain ⟨L, hL, X, ho, eX, h1, h2, -⟩ := T.there o M hM hr
    obtain ⟨-, X', e, hX'⟩ := T.known L hL
    obtain rfl := h.node_inj (e.trans eX.symm)
    exact ⟨_, h1, (hi _).2 ⟨hX', hr.trans h1⟩, L, hL, (T.last o M hM).trans h2.le, Nat.zero_le _, eX⟩
  · rintro _ ⟨L, hL, rfl⟩ _ ⟨M, hM, rfl⟩ - -
    exact one L hL M hM

/-! ## When a new fast lock expires -/

omit h in
open Classical in
theorem max_expiry (ℓ : List Nat) (k c j : Nat) : min (j + k) ((if {e | e ∈ ℓ}.Nonempty then sSup {e | e ∈ ℓ} else j) + c) = min (j + k) (ℓ.max?.elim (j + c) (· + c)) := by
  rcases hm : ℓ.max? with _ | e
  · rw [List.max?_eq_none_iff] at hm
    subst hm
    simp
  · obtain ⟨h1, h2⟩ := List.max?_eq_some_iff.1 hm
    rw [ite_eq_left ⟨e, h1⟩, (show IsGreatest {e | e ∈ ℓ} e from ⟨h1, fun x hx => h2 x hx⟩).csSup_eq]
    rfl

omit [Finite V] in
include hi hv in
/-- **A new fast lock of slot `j` expires at the same time.** `H` are the locks of earlier slots. -/
theorem Stocked.expiry (T : Stocked name has l.root A.locks n (sp.slot t) S) {j : Nat} {H : Set (Chain.Lock (Place onPayload))}
    (hH : ∀ M, M ∈ H ↔ ∃ o, M ∈ part (S.stored l) o ∧ ∀ i, i ≤ n + 1 → compare i n = o → i < j) (hH' : ∀ o, ∀ M ∈ part (S.stored l) o, ∀ i, i < j → compare i n = o → M ∈ H) :
    addsUp sp.k sp.c j H = AC.fastExpiry sp A Φ t j := by
  classical
  have T' := T.live h hi hv
  unfold addsUp AC.fastExpiry
  dsimp only
  rw [← max_expiry]
  have e : {e | ∃ L ∈ H, L.kind = "fast" ∧ e = L.last} = {e | e ∈ ((AC.live sp A Φ t).filter fun l => l.fast && l.slot < j).map EpbsGoldilocks.Lock.expiry} := by
    ext e
    simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨M, hM, hf, rfl⟩
      obtain ⟨o, hM, hj⟩ := (hH M).1 hM
      have hr : l.root ≤ M.block := by
        obtain ⟨N, rfl⟩ : ∃ N, l.pull N N = M := by
          cases o <;> obtain ⟨N, -, e⟩ := hM <;> exact ⟨N, e⟩
        have h1 : l.root ≤ N.block := by
          by_contra h1
          rw [show (l.pull N N).kind = "passed" from ite_eq_right h1] at hf
          exact absurd hf (by decide)
        obtain ⟨Y, hY⟩ := moves_to h hv h1
        rw [pull_stored hY]
        exact hY.1.1.1
      obtain ⟨L, hL, X, ho, -, -, h2, h3⟩ := T'.there o M hM hr
      exact ⟨L, ⟨hL, (h3 hf).1, hj _ (T'.known L hL).1 ho⟩, h2.symm⟩
    · rintro ⟨L, ⟨hL, hf, hj⟩, rfl⟩
      obtain ⟨L₀, -, h1, X, Y, -, -, hY, rfl⟩ := (live_iff h).1 hL
      obtain ⟨M, hM, -, h2, h3⟩ := T'.here _ hL h1 Y rfl hY.1.1.1
      exact ⟨M, hH' _ M hM _ hj rfl, h3 hf, h2.symm⟩
  rw [e]

/-! ## When it confirms early -/

omit h in
/-- The locks that the early check writes. -/
theorem optimistic_new {x : Node} (e : Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) = some x) :
    (AC.optimistic sp A Φ t).locks = ⟨x, sp.slot t, true, AC.fastExpiry sp A Φ t (sp.slot t)⟩ :: AC.live sp A Φ t := by
  classical
  unfold AC.optimistic
  dsimp only
  split_ifs with hg
  all_goals
    change (match Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) with | none => _ | some x => _ : State sp.n).locks = _
    rw [e]
    try rfl

omit h in
/-- If it finds nothing, nothing changes. -/
theorem optimistic_none (e : Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) = none) :
    (AC.optimistic sp A Φ t).locks = A.locks := by
  classical
  unfold AC.optimistic
  dsimp only
  split_ifs with hg
  all_goals
    change (match Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) with | none => _ | some x => _ : State sp.n).locks = _
    rw [e]

omit h in
/-- A new fast lock binds in this slot at least, if it is of this slot or the one before. -/
theorem expiry_live {j : Nat} (hj : sp.slot t ≤ j + 1) : sp.slot t ≤ AC.fastExpiry sp A Φ t j := by
  classical
  unfold AC.fastExpiry
  dsimp only
  have := sp.two_le_k
  have := sp.two_le_c
  refine le_min (by omega) ?_
  rcases hm : (((AC.live sp A Φ t).filter fun l => l.fast && l.slot < j).map EpbsGoldilocks.Lock.expiry).max? with _ | e
  · rw [hm]
    change _ ≤ j + sp.c
    omega
  · rw [hm]
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 (List.max?_eq_some_iff.1 hm).1
    obtain ⟨L₀, -, h1, -, -, -, h2, -⟩ := AC.mem_live (List.mem_filter.1 hL).1
    exact (h1.trans h2.ge).trans (Nat.le_add_right _ _)

omit [Finite V] in
include hi hv in
/-- **When the node confirms early**, the level writes the same lock. -/
theorem Stocked.optimistic (T : Stocked name has l.root A.locks n (sp.slot t) S) (ht : sp.slot t = n + 1) {w : Write V (Place onPayload)} (hX : w.block.block ∈ has) (hl : w.limits = l)
    (e : Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) = some (node name w.block)) :
    Stocked name has l.root (AC.optimistic sp A Φ t).locks n (sp.slot t) (S.write (Fresh.fast sp.k sp.c (moved := false)) (n + 1) w) := by
  have T' := T.live h hi hv
  have hx : addsUp sp.k sp.c (n + 1) ((S.stored l).older ∪ (S.stored l).recent) = AC.fastExpiry sp A Φ t (n + 1) := by
    refine T.expiry h hi hv (fun M => ⟨?_, ?_⟩) ?_
    · rintro (hM | hM)
      · exact ⟨.lt, hM, fun i _ hi => Nat.lt_succ_of_lt (Nat.compare_eq_lt.1 hi)⟩
      · exact ⟨.eq, hM, fun i _ hi => Nat.lt_succ_of_le (Nat.compare_eq_eq.1 hi).le⟩
    · rintro ⟨_ | _ | _, hM, h1⟩
      · exact .inl hM
      · exact .inr hM
      · exact absurd (h1 (n + 1) le_rfl (Nat.compare_eq_gt.2 (Nat.lt_succ_self n))) (lt_irrefl _)
    · rintro (_ | _ | _) M hM i h1 h2
      · exact .inl hM
      · exact .inr hM
      · have := Nat.compare_eq_gt.1 h2
        omega
  rw [optimistic_new e, ht, ← hx]
  rw [ht] at T'
  have hw : S.write (Fresh.fast sp.k sp.c (moved := false)) (n + 1) w =
      ⟨(S.stored l).older, (S.stored l).recent, (S.stored l).new ∪ {⟨"fast", w.block, addsUp sp.k sp.c (n + 1) ((S.stored l).older ∪ (S.stored l).recent)⟩}⟩ := by rw [← hl]; rfl
  rw [hw]
  have gt : compare (n + 1) n = .gt := Nat.compare_eq_gt.2 (Nat.lt_succ_self n)
  constructor
  · intro L hL
    rcases List.mem_cons.1 hL with rfl | hL
    · exact ⟨le_rfl, _, rfl, hX⟩
    · exact T'.known L hL
  · intro L hL hk X eX hR
    rcases List.mem_cons.1 hL with rfl | hL
    · obtain rfl := h.node_inj eX
      change ∃ M ∈ part _ (compare (n + 1) n), _
      rw [gt]
      exact ⟨_, .inr rfl, rfl, rfl, fun _ => rfl⟩
    · obtain ⟨M, hM, h1⟩ := T'.here L hL hk X eX hR
      refine ⟨M, ?_, h1⟩
      rcases ho : compare L.slot n <;> rw [ho] at hM
      exacts [hM, hM, .inl hM]
  · intro o M hM hR
    have old : ∀ o, M ∈ part (S.stored l) o → _ := fun o hM => T'.there o M hM hR
    rcases o with _ | _ | _
    · obtain ⟨L, hL, h1⟩ := old .lt hM; exact ⟨L, List.mem_cons_of_mem _ hL, h1⟩
    · obtain ⟨L, hL, h1⟩ := old .eq hM; exact ⟨L, List.mem_cons_of_mem _ hL, h1⟩
    · rcases hM with hM | rfl
      · obtain ⟨L, hL, h1⟩ := old .gt hM; exact ⟨L, List.mem_cons_of_mem _ hL, h1⟩
      · exact ⟨_, List.mem_cons_self, w.block, gt, rfl, le_rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rintro (_ | _ | _) M hM
    · exact T'.last .lt M hM
    · exact T'.last .eq M hM
    · rcases hM with hM | rfl
      · exact T'.last .gt M hM
      · change n + 1 ≤ addsUp _ _ _ _
        rw [hx]
        exact ht ▸ expiry_live (by omega)

/-! ## When it counts a slot -/

/-- The votes that decide the result of slot `s`: only those that the node could resolve early support something. -/
noncomputable abbrev counts (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (s : Nat) : Declaration sp.n Node :=
  { A.headView Φ s ⊤ with support := (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support }

omit h in
/-- Without a result the locks stay as they are. -/
theorem regular_none (e : Confirmation.getConfirmation Φ n (counts sp A Φ n) = none) : (AC.regular sp A Φ t n).locks = A.locks := by
  classical
  unfold AC.regular
  dsimp only
  rw [e]

/-- What a new lock of slot `n` may be on, below the result `x`. -/
@[expose] def Path (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time) (n : Nat) (x y : Node) : Prop :=
  Confirmation.Candidate Φ n y ∧ y ≠ ⟨sp.genesisRoot, .pending⟩ ∧ Extends Φ y x ∧ ¬ AC.veto sp A Φ t y

omit h in
open Classical in
/-- **The locks that a count writes.** -/
theorem regular_new {x : Node} (e : Confirmation.getConfirmation Φ n (counts sp A Φ n) = some x) : (AC.regular sp A Φ t n).locks =
    ((Confirmation.deepest Φ fun y => Path sp A Φ t n x y ∧ sp.committeeSize ≤ 2 * (counts sp A Φ n).score (Extends Φ y)).map fun y =>
      (⟨y, n, true, AC.fastExpiry sp A Φ t n⟩ : EpbsGoldilocks.Lock)).toList ++
    ((Confirmation.deepest Φ fun y => Path sp A Φ t n x y ∧ ∀ j : Int, (n : Int) - sp.k < j → j < n →
      ∃ w, Function.update A.saved (n : Int) (some x) j = some w ∧ Extends Φ y w).map fun y => (⟨y, n, false, n + sp.k⟩ : EpbsGoldilocks.Lock)).toList ++
    AC.live sp A Φ t := by
  unfold AC.regular
  dsimp only
  rw [e]
  dsimp only
  rfl

/-- What the level makes of its locks at a count with a result (`Quick.counted`). -/
noncomputable abbrev tallied (sp : Goldilocks.AC.ACParams) (l : Limits (Place onPayload)) (committee : Nat → Set V) (n : Nat) (p : Past V (Place onPayload) n) (S : Stock (Place onPayload)) : Stock (Place onPayload) :=
  let T := S.stored l
  ⟨T.older ∪ T.recent ∪ {L ∈ Chain.Lock.backTo (fun X => ∀ M ∈ T.all, OneChain X M.block) '' (Today.locks (fun _ A => A.ncard) committee sp.k sp.c).writes n p T.older | L.block ≠ ⊥}, T.new, ∅⟩

/-- The locks that the level writes at the count of slot `n`, if there is a result. -/
@[expose] def newly (sp : Goldilocks.AC.ACParams) (l : Limits (Place onPayload)) (committee : Nat → Set V) (n : Nat) (p : Past V (Place onPayload) n) (S : Stock (Place onPayload)) : Set (Chain.Lock (Place onPayload)) :=
  {L ∈ Chain.Lock.backTo (fun X => ∀ M ∈ (S.stored l).all, OneChain X M.block) '' (Today.locks (fun _ A => A.ncard) committee sp.k sp.c).writes n p (S.stored l).older | L.block ≠ ⊥}

include hi hv in
/-- **When the node counts slot `n`**, the level writes the same locks. The node has the results of
the last slots, and `X₀` is that of slot `n`. A new fast lock of the level is one of the node. -/
theorem Stocked.regular (fin : ∀ X : Place onPayload, ({Y | Y ≤ X} : Set (Place onPayload)).Finite) (T : Stocked name has l.root A.locks n (sp.slot t) S)
    (one : ∀ L ∈ (S.stored l).all, ∀ M ∈ (S.stored l).all, OneChain L.block M.block)
    (ht : sp.slot t = n + 1) (v : SameVotes name who Φ W (counts sp A Φ n) place) (hf : Fit Φ n (counts sp A Φ n)) (hs : (committee n).ncard = sp.committeeSize)
    (genesis : node name (⊥ : Place onPayload) = ⟨sp.genesisRoot, .pending⟩) {X₀ : Place onPayload} (e : Confirmation.getConfirmation Φ n (counts sp A Φ n) = some (node name X₀))
    (p : Past V (Place onPayload) n) (hp : p n le_rfl = ⟨W.resolved, W.all, some X₀⟩)
    (none' : ∀ j : Int, j < 0 → A.saved j = none)
    (some' : ∀ j, ∀ hj : j < n, ∀ w, A.saved (j : Int) = some w → ∃ Y, (p j hj.le).result = some Y ∧ node name Y = w)
    (some'' : ∀ j, ∀ hj : j < n, ∀ Y, (p j hj.le).result = some Y → A.saved (j : Int) = some (node name Y) ∧ Y.block ∈ has) :
    Stocked name has l.root (AC.regular sp A Φ t n).locks (n + 1) (sp.slot t) (tallied sp l committee n p S) ∧
      ∀ M ∈ newly sp l committee n p S, M.kind = "fast" → l.root ≤ M.block → ∃ L ∈ (AC.regular sp A Φ t n).locks, L.slot = n ∧ L.fast = true ∧ node name M.block = L.target ∧ M.last = L.expiry ∧ L.expiry = AC.fastExpiry sp A Φ t n := by
  classical
  have T' := T.live h hi hv
  obtain ⟨top, htop, htopi, etop⟩ := T.anchor h hi one
  have hc := Paper.numbersCount V
  set F := fun X : Place onPayload => ∀ M ∈ (S.stored l).all, OneChain X M.block with hF
  have fits : ∀ {C : Place onPayload}, In name Φ C → (¬ AC.veto sp A Φ t (node name C) ↔ F C) := fun hC => (veto_iff h htop htopi etop hC).trans ⟨fun h1 M hM => h1 _ ⟨M, hM, rfl⟩, by rintro h1 _ ⟨M, hM, rfl⟩; exact h1 M hM⟩
  have down : ∀ {C E : Place onPayload}, C ≤ E → F E → F C := fun h1 h2 M hM => (h2 M hM).elim (fun h3 => .inl (h1.trans h3)) fun h3 => tree h.tree _ _ _ h1 h3
  have hx : addsUp sp.k sp.c n (S.stored l).older = AC.fastExpiry sp A Φ t n := by
    refine T.expiry h hi hv (fun M => ⟨fun hM => ⟨.lt, hM, fun i _ hi => Nat.compare_eq_lt.1 hi⟩, ?_⟩) ?_
    · rintro ⟨_ | _ | _, hM, h1⟩
      · exact hM
      · exact absurd (h1 n (Nat.le_succ n) (Nat.compare_eq_eq.2 rfl)) (lt_irrefl _)
      · exact absurd (h1 (n + 1) le_rfl (Nat.compare_eq_gt.2 (Nat.lt_succ_self n))) (by omega)
    · intro o M hM i h1 h2
      obtain rfl : o = .lt := h2.symm.trans (Nat.compare_eq_lt.2 h1)
      exact hM
  have F0 : F ⊥ := fun _ _ => .inl bot_le
  -- the place that `F` lets a lock back to
  have back : ∀ {C E : Place onPayload}, C ≤ E → F C → C ≤ highestUpTo F E := fun {C E} h1 h2 => by
    obtain ⟨G, hG⟩ := greatest (S := {C | C ≤ E ∧ F C}) ((fin E).subset fun _ h => h.1) ⟨C, h1, h2⟩ fun X hX Y hY => tree h.tree X Y E hX.1 hY.1
    rw [highest_is hG]
    exact hG.2 ⟨h1, h2⟩
  -- the result, and what is below it
  obtain ⟨R, eR, ⟨hR, maj⟩, -⟩ := (result_iff h v hf).2 _ e
  obtain rfl := h.node_inj eR
  obtain ⟨x, Y₀, hY₀, hRY⟩ := voter hc maj
  have cand : ∀ {C : Place onPayload}, C ≤ R → l.root ≤ C → In name Φ C ∧ Confirmation.Candidate Φ n (node name C) := fun h1 h2 => candidate h v hf hY₀ (h1.trans hRY) h2
  have hRi := (cand le_rfl hR).1
  have path : ∀ {C : Place onPayload}, l.root ≤ C ∧ C ≤ R ∧ C ≠ ⊥ ∧ F C ↔ In name Φ C ∧ Path sp A Φ t n (node name R) (node name C) := by
    intro C
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨h5, h6⟩ := cand h2 h1
      exact ⟨h5, h6, fun h7 => h3 (h.node_inj (h7.trans genesis.symm)), (h.extends_iff h5 hRi).2 h2, (fits h5).2 h4⟩
    · rintro ⟨h1, -, h3, h4, h5⟩
      exact ⟨h.root_le h1, (h.extends_iff h1 hRi).1 h4, fun h6 => h3 (h6 ▸ genesis), (fits h1).1 h5⟩
  have hroot : ∀ {q : Node → Prop} (y : Node), Path sp A Φ t n (node name R) y ∧ q y → ∃ C ∈ Φ.tree, C.root = y.root := fun y hy => let ⟨⟨C, hC, _, e, _⟩, _⟩ := hy.1; ⟨C, hC, e⟩
  have half : ∀ {C : Place onPayload}, In name Φ C → (sp.committeeSize ≤ 2 * (counts sp A Φ n).score (Extends Φ (node name C)) ↔ (committee n).ncard ≤ 2 * (support W.resolved W.all C).ncard) := fun hC => by rw [v.support_eq h hC, hs]
  have halfDown : ∀ {C E : Place onPayload}, C ≤ E → (committee n).ncard ≤ 2 * (support W.resolved W.all E).ncard → (committee n).ncard ≤ 2 * (support W.resolved W.all C).ncard := fun h1 h2 =>
    h2.trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard (fun x ⟨⟨X, hX, h3⟩, h4⟩ => ⟨⟨X, hX, h1.trans h3⟩, h4⟩) (Set.toFinite _)))
  have hH : ∀ X : Place onPayload, X ∈ HalfSupport (fun _ A => A.ncard) committee n (p n le_rfl) ↔ X ≤ R ∧ (committee n).ncard ≤ 2 * (support W.resolved W.all X).ncard := by
    intro X
    unfold HalfSupport
    rw [hp]
    exact ⟨fun ⟨⟨R', h1, h2⟩, h3⟩ => ⟨Option.some.inj h1 ▸ h2, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨R, rfl, h1⟩, h2⟩⟩
  have rests : ∀ {C : Place onPayload}, In name Φ C → C ≤ R → ((∀ j : Int, (n : Int) - sp.k < j → j < n → ∃ w, Function.update A.saved (n : Int) (some (node name R)) j = some w ∧ Extends Φ (node name C) w) ↔ p.Rests sp.k C) := by
    intro C hC hCR
    constructor
    · intro h1
      refine ⟨?_, fun i hin hi => ?_⟩
      · by_contra h2
        obtain ⟨w, h3, -⟩ := h1 (-1) (by omega) (by omega)
        rw [Function.update_of_ne (by omega), none' _ (by omega)] at h3
        cases h3
      · rcases hin.eq_or_lt with rfl | hlt
        · exact ⟨R, by rw [hp], hCR⟩
        · obtain ⟨w, h3, h4⟩ := h1 i (by omega) (by omega)
          rw [Function.update_of_ne (by omega)] at h3
          obtain ⟨Y, h5, rfl⟩ := some' i hlt w h3
          obtain ⟨Z, h6, -, h7⟩ := (h.extends_node hC).1 h4
          exact ⟨Y, h5, h.node_inj h6 ▸ h7⟩
    · rintro ⟨h1, h2⟩ j h3 h4
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
      have hlt : i < n := by omega
      obtain ⟨Y, h5, h6⟩ := h2 i hlt.le (by omega)
      obtain ⟨h7, h8⟩ := some'' i hlt Y h5
      refine ⟨node name Y, by rw [Function.update_of_ne (by omega)]; exact h7, (h.extends_iff hC ((hi Y).2 ⟨h8, (h.root_le hC).trans h6⟩)).2 h6⟩
  have old : ∀ {X : Place onPayload}, F X → ∀ M ∈ (S.stored l).older, OneChain X M.block := fun h1 M hM => h1 M (.inl (.inl hM))
  set N := {L ∈ Chain.Lock.backTo F '' (Today.locks (fun _ A => A.ncard) committee sp.k sp.c).writes n p (S.stored l).older | L.block ≠ ⊥} with hN
  -- each new lock of the node is one of the level
  have fast1 : ∀ y, Confirmation.deepest Φ (fun y => Path sp A Φ t n (node name R) y ∧ sp.committeeSize ≤ 2 * (counts sp A Φ n).score (Extends Φ y)) = some y →
      ∃ M ∈ N, In name Φ M.block ∧ node name M.block = y ∧ M.last = AC.fastExpiry sp A Φ t n ∧ M.kind = "fast" := by
    intro y hy
    obtain ⟨Y, rfl, hYi, ⟨h1, h2⟩, h3⟩ := h.deepest_from (onPayload := onPayload) hroot hy
    obtain ⟨h4, h5, h6, h7⟩ := path.2 ⟨hYi, h1⟩
    have h8 := (half hYi).1 h2
    obtain ⟨G, hG⟩ := greatest (S := {X ∈ HalfSupport (fun _ A => A.ncard) committee n (p n le_rfl) | ∀ M ∈ (S.stored l).older, OneChain X M.block}) ((fin R).subset fun X hX => ((hH X).1 hX.1).1)
      ⟨Y, (hH Y).2 ⟨h5, h8⟩, old h7⟩ fun X hX Z hZ => tree h.tree X Z R ((hH X).1 hX.1).1 ((hH Z).1 hZ.1).1
    have hYG := hG.2 ⟨(hH Y).2 ⟨h5, h8⟩, old h7⟩
    obtain ⟨hGR, hGh⟩ := (hH G).1 hG.1.1
    have eb : highestUpTo F G = Y := highest_is ⟨⟨hYG, h7⟩, fun C ⟨hC, hFC⟩ => by
      rcases tree h.tree C Y G hC hYG with h9 | h9
      · exact h9
      have hCp := path.1 ⟨h4.trans h9, hC.trans hGR, fun h => h6 (le_bot_iff.1 (h9.trans h.le)), hFC⟩
      exact h3 C hCp.1 ⟨hCp.2, (half hCp.1).2 (halfDown hC hGh)⟩ (.inr h9)⟩
    refine ⟨Chain.Lock.backTo F ⟨"fast", G, addsUp sp.k sp.c n (S.stored l).older⟩, ⟨⟨_, .inr ⟨rfl, fun h => h6 (le_bot_iff.1 (hYG.trans h.le)), rfl, hG⟩, rfl⟩, ?_⟩, ?_⟩
    · change highestUpTo F G ≠ ⊥
      rwa [eb]
    · change In name Φ (highestUpTo F G) ∧ node name (highestUpTo F G) = _ ∧ _
      rw [eb]
      exact ⟨hYi, rfl, hx, rfl⟩
  have slow1 : ∀ y, Confirmation.deepest Φ (fun y => Path sp A Φ t n (node name R) y ∧ ∀ j : Int, (n : Int) - sp.k < j → j < n → ∃ w, Function.update A.saved (n : Int) (some (node name R)) j = some w ∧ Extends Φ y w) = some y →
      ∃ M ∈ N, In name Φ M.block ∧ node name M.block = y ∧ M.last = n + sp.k := by
    intro y hy
    obtain ⟨Y, rfl, hYi, ⟨h1, h2⟩, -⟩ := h.deepest_from (onPayload := onPayload) hroot hy
    obtain ⟨h4, h5, h6, h7⟩ := path.2 ⟨hYi, h1⟩
    have eb : highestUpTo F Y = Y := highestUpTo_eq h7
    refine ⟨Chain.Lock.backTo F ⟨"slow", Y, n + sp.k⟩, ⟨⟨_, .inl ⟨rfl, (rests hYi h5).1 h2, rfl⟩, rfl⟩, ?_⟩, ?_⟩
    · change highestUpTo F Y ≠ ⊥
      rwa [eb]
    · change In name Φ (highestUpTo F Y) ∧ node name (highestUpTo F Y) = _ ∧ _
      rw [eb]
      exact ⟨hYi, rfl, rfl⟩
  -- and each new lock of the level is one of the node, or below one
  have new2 : ∀ M ∈ N, l.root ≤ M.block → ∃ L ∈ (AC.regular sp A Φ t n).locks, L.slot = n ∧ ∃ X, node name X = L.target ∧ M.block ≤ X ∧ M.last = L.expiry ∧ (M.kind = "fast" → L.fast = true ∧ M.block = X) := by
    rintro _ ⟨⟨L, hL, rfl⟩, hb⟩ hr
    rw [regular_new e]
    have hF' : F (highestUpTo F L.block) := highestUpTo_stays F0 _
    rcases hL with ⟨h1, h2, h3⟩ | ⟨h1, -, h3, h4⟩
    · have h5 : L.block ≤ R := by
        obtain ⟨R', h6, h7⟩ := h2.2 n le_rfl (by have := sp.two_le_k; omega)
        rw [hp] at h6
        exact Option.some.inj h6 ▸ h7
      have h6 := (highestUpTo_le F L.block).trans h5
      have h7 := path.1 ⟨hr, h6, hb, hF'⟩
      have h8 : p.Rests sp.k (highestUpTo F L.block) := ⟨h2.1, fun i a b => let ⟨Y, h9, h10⟩ := h2.2 i a b; ⟨Y, h9, (highestUpTo_le F L.block).trans h10⟩⟩
      obtain ⟨Y, hY⟩ := greatest (S := {Y | In name Φ Y ∧ Path sp A Φ t n (node name R) (node name Y) ∧ ∀ j : Int, (n : Int) - sp.k < j → j < n → ∃ w, Function.update A.saved (n : Int) (some (node name R)) j = some w ∧ Extends Φ (node name Y) w})
        ((fin R).subset fun Y hY => (path.2 ⟨hY.1, hY.2.1⟩).2.1) ⟨_, h7.1, h7.2, (rests h7.1 h6).2 h8⟩ fun Y hY Z hZ => tree h.tree Y Z R (path.2 ⟨hY.1, hY.2.1⟩).2.1 (path.2 ⟨hZ.1, hZ.2.1⟩).2.1
      refine ⟨⟨node name Y, n, false, n + sp.k⟩, List.mem_append_left _ (List.mem_append_right _ ?_), rfl, Y, rfl, hY.2 ⟨h7.1, h7.2, (rests h7.1 h6).2 h8⟩, h3, fun h9 => ?_⟩
      · rw [h.deepest_is hroot hY]
        exact List.mem_singleton.2 rfl
      · change L.kind = "fast" at h9
        rw [h1] at h9
        exact absurd h9 (by decide)
    · obtain ⟨h5, h5'⟩ := (hH _).1 h4.1.1
      have h6 := (highestUpTo_le F L.block).trans h5
      have h7 := path.1 ⟨hr, h6, hb, hF'⟩
      have h8 : IsGreatest {Y | In name Φ Y ∧ Path sp A Φ t n (node name R) (node name Y) ∧ sp.committeeSize ≤ 2 * (counts sp A Φ n).score (Extends Φ (node name Y))} (highestUpTo F L.block) := by
        refine ⟨⟨h7.1, h7.2, (half h7.1).2 (halfDown (highestUpTo_le F L.block) h5')⟩, fun Y ⟨a, b, c⟩ => ?_⟩
        obtain ⟨-, h9, -, h10⟩ := path.2 ⟨a, b⟩
        exact back (h4.2 ⟨(hH Y).2 ⟨h9, (half a).1 c⟩, old h10⟩) h10
      refine ⟨⟨node name (highestUpTo F L.block), n, true, AC.fastExpiry sp A Φ t n⟩, List.mem_append_left _ (List.mem_append_left _ ?_), rfl, _, rfl, le_rfl, h3.trans hx, fun _ => ⟨rfl, rfl⟩⟩
      rw [h.deepest_is hroot h8]
      exact List.mem_singleton.2 rfl
  -- what the locks of the node are now
  have mem : ∀ L ∈ (AC.regular sp A Φ t n).locks, L ∈ AC.live sp A Φ t ∨ L.slot = n ∧ sp.slot t ≤ L.expiry ∧ ∃ M ∈ N, In name Φ M.block ∧ node name M.block = L.target ∧ M.last = L.expiry ∧ (L.fast = true → M.kind = "fast") := by
    intro L hL
    rw [regular_new e] at hL
    rcases List.mem_append.1 hL with hL | hL
    · right
      rcases List.mem_append.1 hL with hL | hL
      · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hL)
        obtain ⟨M, h1, h2, h3, h4, h5⟩ := fast1 y hy
        exact ⟨rfl, expiry_live ht.le, M, h1, h2, h3, h4, fun _ => h5⟩
      · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hL)
        obtain ⟨M, h1, h2, h3, h4⟩ := slow1 y hy
        exact ⟨rfl, by change sp.slot t ≤ n + sp.k; have := sp.two_le_k; omega, M, h1, h2, h3, h4, fun h => by cases h⟩
    · exact .inl hL
  have keep : ∀ {L}, L ∈ AC.live sp A Φ t → L ∈ (AC.regular sp A Φ t n).locks := fun hL => by rw [regular_new e]; exact List.mem_append_right _ hL
  have lt : ∀ {i}, i ≤ n → compare i (n + 1) = .lt := fun hi => Nat.compare_eq_lt.2 (Nat.lt_succ_of_le hi)
  refine ⟨?_, fun M hM hk hr => ?_⟩
  swap
  · obtain ⟨L, hL, h1, X, h2, -, h3, h4⟩ := new2 M hM hr
    obtain ⟨h5, h6⟩ := h4 hk
    refine ⟨L, hL, h1, h5, h6 ▸ h2, h3, h3.symm.trans ?_⟩
    obtain ⟨⟨N, hN, rfl⟩, -⟩ := hM
    rcases hN with ⟨h7, -⟩ | ⟨-, -, h7, -⟩
    · exact absurd (h7.symm.trans hk) (by decide)
    · exact h7.trans hx
  constructor
  · intro L hL
    rcases mem L hL with hL | ⟨h1, -, M, -, h2, h3, -⟩
    · obtain ⟨h1, h2⟩ := T'.known L hL
      exact ⟨h1.trans (Nat.le_succ _), h2⟩
    · exact ⟨by omega, M.block, h3, ((hi _).1 h2).1⟩
  · intro L hL hk X eX hR'
    rcases mem L hL with hL | ⟨h1, -, M, hM, -, h3, h4⟩
    · obtain ⟨M, hM, h1⟩ := T'.here L hL hk X eX hR'
      have h2 := (T'.known L hL).1
      refine ⟨M, ?_, h1⟩
      rcases ho : compare L.slot n <;> rw [ho] at hM
      · rw [lt (Nat.compare_eq_lt.1 ho).le]; exact .inl (.inl hM)
      · rw [lt (Nat.compare_eq_eq.1 ho).le]; exact .inl (.inr hM)
      · rw [Nat.compare_eq_eq.2 (show L.slot = n + 1 by have := Nat.compare_eq_gt.1 ho; omega)]; exact hM
    · rw [lt h1.le]
      exact ⟨M, .inr hM, h.node_inj (h3.trans eX.symm), h4⟩
  · intro o M hM hr
    have old : ∀ o', M ∈ part (S.stored l) o' → (∀ i, i ≤ n + 1 → compare i n = o' → compare i (n + 1) = o) → _ := fun o' hM h1 =>
      let ⟨L, hL, X, ho, h2⟩ := T'.there o' M hM hr
      (⟨L, keep hL, X, h1 _ (T'.known L hL).1 ho, h2⟩ : ∃ L ∈ (AC.regular sp A Φ t n).locks, ∃ X : Place onPayload, compare L.slot (n + 1) = o ∧ node name X = L.target ∧ M.block ≤ X ∧ M.last = L.expiry ∧ (M.kind = "fast" → L.fast = true ∧ M.block = X))
    rcases o with _ | _ | _
    · rcases hM with (hM | hM) | hM
      · exact old .lt hM fun i _ h1 => lt (Nat.compare_eq_lt.1 h1).le
      · exact old .eq hM fun i _ h1 => lt (Nat.compare_eq_eq.1 h1).le
      · obtain ⟨L, hL, h1, X, h2⟩ := new2 M hM hr
        exact ⟨L, hL, X, lt h1.le, h2⟩
    · exact old .gt hM fun i h2 h1 => Nat.compare_eq_eq.2 (by have := Nat.compare_eq_gt.1 h1; omega)
    · exact hM.elim
  · rintro (_ | _ | _) M hM
    · rcases hM with (hM | hM) | ⟨⟨L, hL, rfl⟩, -⟩
      · exact T'.last .lt M hM
      · exact T'.last .eq M hM
      · rcases hL with ⟨-, -, h3⟩ | ⟨-, -, h3, -⟩
        · change _ ≤ L.last
          have := sp.two_le_k
          omega
        · change _ ≤ L.last
          rw [h3, hx]
          exact expiry_live ht.le
    · exact T'.last .gt M hM
    · exact hM.elim

/-! ## All locks stay on one chain -/

/-- All locks of the level are on one chain. -/
abbrev Chained (S : Stock (Place onPayload)) : Prop := ∀ L ∈ S.all, ∀ M ∈ S.all, OneChain L.block M.block

omit h in
omit [Finite V] in
theorem Chained.stored (ht : Chain.Tree B) (hS : Chained S) (l : Limits (Place onPayload)) : Chained (S.stored l) := by
  have from' : ∀ L ∈ (S.stored l).all, ∃ M ∈ S.all, L.block ≤ M.block := by
    rintro _ ((⟨M, hM, rfl⟩ | ⟨M, hM, rfl⟩) | ⟨M, hM, rfl⟩)
    exacts [⟨M, .inl (.inl hM), highestUpTo_le _ _⟩, ⟨M, .inl (.inr hM), highestUpTo_le _ _⟩, ⟨M, .inr hM, highestUpTo_le _ _⟩]
  intro L hL M hM
  obtain ⟨L', hL', h1⟩ := from' L hL
  obtain ⟨M', hM', h2⟩ := from' M hM
  exact one_down (fun X Y C hX hY => tree ht X Y C hX hY) (hS L' hL' M' hM') h1 h2

omit h in
theorem Chained.given (ht : Chain.Tree B) (hS : Chained S) (l : Limits (Place onPayload)) (committee : Nat → Set V) (m : Nat) (W : Look V (Place onPayload)) : Chained (given l committee m W S) := by
  have from' : ∀ L ∈ (EpbsRules.given l committee m W S).all, ∃ M ∈ S.all, L.block ≤ M.block := by
    rintro _ ((⟨M, hM, rfl⟩ | ⟨M, hM, rfl⟩) | ⟨M, hM, rfl⟩)
    exacts [⟨M, .inl (.inl hM), highestUpTo_le _ _⟩, ⟨M, .inl (.inr hM), highestUpTo_le _ _⟩, ⟨M, .inr hM, highestUpTo_le _ _⟩]
  intro L hL M hM
  obtain ⟨L', hL', h1⟩ := from' L hL
  obtain ⟨M', hM', h2⟩ := from' M hM
  exact one_down (fun X Y C hX hY => tree ht X Y C hX hY) (hS L' hL' M' hM') h1 h2

omit h in
/-- A count with a result writes locks below this result that no lock is against. -/
theorem Chained.tallied (ht : Chain.Tree B) (hS : Chained S) {p : Past V (Place onPayload) n} {R : Place onPayload} (hR : (p n le_rfl).result = some R) :
    Chained (tallied sp l committee n p S) := by
  have h2 := hS.stored ht l
  have sub : ∀ L ∈ (EpbsRules.tallied sp l committee n p S).all, L ∈ (S.stored l).all ∨ L.block ≤ R ∧ ∀ M ∈ (S.stored l).all, OneChain L.block M.block := by
    rintro L ((((hL | hL) | hL) | hL) | hL)
    · exact .inl (.inl (.inl hL))
    · exact .inl (.inl (.inr hL))
    · obtain ⟨⟨N, hN, rfl⟩, -⟩ := hL
      refine .inr ⟨(highestUpTo_le _ _).trans ?_, highestUpTo_stays (stays := fun X => ∀ M ∈ (S.stored l).all, OneChain X M.block) (fun _ _ => .inl bot_le) _⟩
      rcases hN with ⟨-, h3, -⟩ | ⟨-, -, -, h3⟩
      · obtain ⟨R', h4, h5⟩ := h3.2 n le_rfl (by have := sp.two_le_k; omega)
        exact Option.some.inj (hR.symm.trans h4) ▸ h5
      · obtain ⟨R', h4, h5⟩ := h3.1.1.1
        exact Option.some.inj (hR.symm.trans h4) ▸ h5
    · exact .inl (.inr hL)
    · exact hL.elim
  intro L hL M hM
  rcases sub L hL with h3 | ⟨h3, h4⟩ <;> rcases sub M hM with h5 | ⟨h5, h6⟩
  · exact h2 L h3 M h5
  · exact (h6 L h3).symm
  · exact h4 M h5
  · exact tree ht _ _ _ h3 h5

/-- info: 'Consensus.Layers.Slots.EpbsRules.Stocked.unlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stocked.unlock
/-- info: 'Consensus.Layers.Slots.EpbsRules.Stocked.optimistic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stocked.optimistic
/-- info: 'Consensus.Layers.Slots.EpbsRules.Stocked.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stocked.regular
/-- info: 'Consensus.Layers.Slots.EpbsRules.Stocked.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stocked.start
/-- info: 'Consensus.Layers.Slots.EpbsRules.Stocked.anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stocked.anchor

end Consensus.Layers.Slots.EpbsRules
end
