module
public import ConsensusLeanTest.Layers.GiveUp.Rule
public import ConsensusLeanTest.Layers.Optimistic.Rule
public import ConsensusLeanTest.Layers.Slots.EpbsResults
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.Guide
import ConsensusLeanTest.Layers.Check.Move
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

public section

/-! # Today's ePBS node and the level move locks alike

Today's node moves its locks in two ways. `live` moves a lock down to a place that it may cross, and
drops it if there is none. `unlock` moves an older lock down to a place that less than half of the
committee opposes. The level does both in one step (`Limits.pull` after `givingUp`), and a lock with
nowhere to go ends at the root.

* `live_iff`: the locks that `live` leaves.
* `unlock_live`: the locks that are left after `unlock`.
* `anchor_start`: the walk of today's node starts at the highest lock of the level, or at the root.
  This is what `Moment.highest` and `Moment.start` ask for. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs Framed Relation TodayEpbs

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop}
  {sp : Goldilocks.AC.ACParams} {name slot : B → Nat} {who : V ≃ Fin sp.n} {A : State sp.n}
  {Φ : Frame sp.n} {t : Time} {l : Limits (Place onPayload)} {S : Look V (Place onPayload)}
  {D : Declaration sp.n Node} {place : Node → Place onPayload} {committee : Nat → Set V}
  {m batch : Nat}

theorem highest_is {P : Type} [PartialOrder P] [OrderBot P] {p : P → Prop} {X Y : P}
    (h : IsGreatest {C | C ≤ X ∧ p C} Y) : highestUpTo p X = Y := by
  unfold highestUpTo
  rw [dite_eq_left ⟨Y, h⟩]
  exact IsGreatest.unique (Exists.choose_spec (⟨Y, h⟩ : ∃ C, IsGreatest {C | C ≤ X ∧ p C} C)) h

omit [Finite V] [OrderBot B] in
theorem Sees.cross_in (h : Sees name slot A.holds A.sampled Φ l) {X : Place onPayload}
    (hX : X ∈ l.cross) : In name Φ X :=
  let ⟨C, hC, e, _⟩ := h.cross_all.1 hX
  ⟨C, hC.1, e⟩

omit [Finite V] [OrderBot B] in
theorem cross_down {X Y : Place onPayload} (hY : Y ∈ l.cross) (hX : l.root ≤ X) (h : X ≤ Y) :
    X ∈ l.cross :=
  let ⟨_, W, hW, h1⟩ := hY
  ⟨hX, W, hW, h.trans h1⟩

omit [Finite V] [OrderBot B] in
/-- **What `live` leaves**: each lock on a block of the frame moves to the highest place up to there
that may be crossed. -/
theorem live_iff (h : Sees name slot A.holds A.sampled Φ l) {L' : EpbsGoldilocks.Lock} :
    L' ∈ AC.live sp A Φ t ↔ ∃ L ∈ A.locks, sp.slot t ≤ L.expiry ∧ ∃ X Y : Place onPayload,
      In name Φ X ∧ node name X = L.target ∧ IsGreatest {C | C ∈ l.cross ∧ C ≤ X} Y ∧
        L' = { L with target := node name Y } := by
  classical
  have hp : ∀ (x y : Node), AC.domain sp A Φ Φ.tree y ∧ Extends Φ y x →
      ∃ C ∈ Φ.tree, C.root = y.root := fun x y hy =>
    let ⟨⟨C, hC, e, _⟩, _⟩ := hy; ⟨C, hC.1, e⟩
  have eq : ∀ {X : Place onPayload}, In name Φ X → {C | C ∈ l.cross ∧ C ≤ X} =
      {C | In name Φ C ∧ AC.domain sp A Φ Φ.tree (node name C) ∧
        Extends Φ (node name C) (node name X)} := fun {X} hX => by
    ext C
    constructor
    · exact fun h1 => ⟨h.cross_in h1.1, h.cross_all.1 h1.1, (h.extends_iff (h.cross_in h1.1) hX).2 h1.2⟩
    · exact fun h1 => ⟨h.cross_all.2 h1.2.1, (h.extends_iff h1.1 hX).1 h1.2.2⟩
  unfold AC.live
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨L, hL, hs⟩
    split_ifs at hs with hc
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨X, hX⟩ := h.place (onPayload := onPayload) hc.2
    have hXi : In name Φ X := let ⟨C, hC, e⟩ := hc.2
      ⟨C, hC, e.trans (congrArg Node.root hX.symm)⟩
    obtain ⟨Y, rfl, h1, h2, h3⟩ := h.deepest_from (onPayload := onPayload) (hp _) hy
    refine ⟨L, hL, hc.1, X, Y, hXi, hX, ?_, rfl⟩
    rw [eq hXi]
    rw [← hX] at h2 h3
    refine ⟨⟨h1, h2⟩, fun C hC => h3 C hC.1 hC.2 ?_⟩
    exact tree h.tree C Y X ((h.extends_iff hC.1 hXi).1 hC.2.2) ((h.extends_iff h1 hXi).1 h2.2)
  · rintro ⟨L, hL, hs, X, Y, hXi, hX, hY, rfl⟩
    refine ⟨L, hL, ?_⟩
    have hr : ∃ C ∈ Φ.tree, C.root = L.target.root := let ⟨C, hC, e⟩ := hXi
      ⟨C, hC, e.trans (congrArg Node.root hX)⟩
    rw [ite_eq_left ⟨hs, hr⟩]
    rw [eq hXi] at hY
    rw [← hX]
    rw [h.deepest_is (hp _) hY]
    rfl

/-! ## Giving up -/

/-- Less than half of the committee opposes a place: this is what the level asks. -/
abbrev Few (committee : Nat → Set V) (m : Nat) (S : Look V (Place onPayload))
    (C : Place onPayload) : Prop := Tolerated (fun _ A => A.ncard) committee m S C

open Classical in
/-- As many oppose a place. -/
theorem few_iff (h : Sees name slot A.holds A.sampled Φ l) (v : SameVotes name who Φ S D place)
    (hc : heard S.all ⊆ committee m) (hs : (committee m).ncard = sp.committeeSize)
    {C : Place onPayload} (hC : In name Φ C) : Few committee m S C ↔
      2 * (D.participants.filter fun i => 1 < (D.held.filter fun y => y.signer = i).card ∨
        ∃ y ∈ D.support, y.signer = i ∧ ¬ Extends Φ (node name C) y.target ∧
          ¬ Extends Φ y.target (node name C)).card < sp.committeeSize := by
  change 2 * (opponents S C ∩ committee m).ncard < (committee m).ncard ↔ _
  rw [hs, card_eq (who := who) (F := D.participants.filter fun i =>
    1 < (D.held.filter fun y => y.signer = i).card ∨ ∃ y ∈ D.support, y.signer = i ∧
      ¬ Extends Φ (node name C) y.target ∧ ¬ Extends Φ y.target (node name C)) fun x => ?_]
  rw [Finset.mem_filter, ← v.heard_iff, ← v.twice_iff]
  constructor
  · rintro ⟨h1 | h1, -⟩
    · obtain ⟨Y, hY, hn⟩ := h1
      obtain ⟨y, hy, h2, rfl⟩ := (v.resolved x Y).1 hY
      exact ⟨⟨_, v.look_sub hY⟩, .inr ⟨y, hy, h2, fun h3 => hn (.inr ((v.above_iff h hC hy).1 h3)),
        fun h3 => hn (.inl ((v.below_iff h hC hy).1 h3))⟩⟩
    · obtain ⟨Y, _, hY, -⟩ := id h1
      exact ⟨⟨Y, hY⟩, .inl h1⟩
  · rintro ⟨h1, h2 | ⟨y, hy, h2, h3, h4⟩⟩
    · exact ⟨.inr h2, hc h1⟩
    · refine ⟨.inl ⟨_, (v.resolved x _).2 ⟨y, hy, h2, rfl⟩, ?_⟩, hc h1⟩
      rintro (h5 | h5)
      · exact h4 ((v.below_iff h hC hy).2 h5)
      · exact h3 ((v.above_iff h hC hy).2 h5)

/-- What few oppose is so for all below it. -/
theorem few_down (ht : Chain.Tree B) {C E : Place onPayload} (h : C ≤ E)
    (hE : Few committee m S E) : Few committee m S C := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ (Set.toFinite _))) hE
  refine Set.inter_subset_inter_left _ fun x hx => hx.imp_left fun ⟨Y, hY, hn⟩ => ⟨Y, hY, ?_⟩
  exact fun h1 => hn (h1.elim (fun h1 => tree ht Y C E h1 h) fun h1 => .inr (h.trans h1))

/-- Where `unlock` moves a lock from `Y`: to the highest place up to there that few oppose, or to
the root if there is none. -/
@[expose] def Dest (l : Limits (Place onPayload)) (committee : Nat → Set V) (m : Nat)
    (S : Look V (Place onPayload)) (Y Z : Place onPayload) : Prop :=
  IsGreatest {C | l.root ≤ C ∧ C ≤ Y ∧ (Few committee m S C ∨ C = l.root)} Z

omit [Finite V] in
omit [OrderBot B] in
theorem dest_exists (h : Sees name slot A.holds A.sampled Φ l) {Y : Place onPayload}
    (hY : In name Φ Y) : ∃ Z, Dest l committee m S Y Z := by
  refine greatest (h.finite.subset fun C hC => h.down hY hC.2.1 (block_le hC.1))
    ⟨l.root, le_rfl, h.root_le hY, .inr rfl⟩ fun C hC E hE => tree h.tree C E Y hC.2.1 hE.2.1

open Classical in
theorem dest_eq (h : Sees name slot A.holds A.sampled Φ l) (v : SameVotes name who Φ S D place)
    (hc : heard S.all ⊆ committee m) (hs : (committee m).ncard = sp.committeeSize)
    {Y Z : Place onPayload} (hY : In name Φ Y) (hZ : Dest l committee m S Y Z) :
    (Confirmation.deepest Φ fun x => Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x (node name Y) ∧
      2 * (D.participants.filter fun i => 1 < (D.held.filter fun y => y.signer = i).card ∨
        ∃ y ∈ D.support, y.signer = i ∧ ¬ Extends Φ x y.target ∧
          ¬ Extends Φ y.target x).card < sp.committeeSize).getD ⟨Φ.F.root, .pending⟩ =
      node name Z := by
  have key : ∀ C, In name Φ C → ((Extends Φ ⟨Φ.F.root, .pending⟩ (node name C) ∧
      Extends Φ (node name C) (node name Y) ∧
      2 * (D.participants.filter fun i => 1 < (D.held.filter fun y => y.signer = i).card ∨
        ∃ y ∈ D.support, y.signer = i ∧ ¬ Extends Φ (node name C) y.target ∧
          ¬ Extends Φ y.target (node name C)).card < sp.committeeSize) ↔
      l.root ≤ C ∧ C ≤ Y ∧ Few committee m S C) := fun C hC => by
    rw [← h.root, h.extends_iff h.root_in hC, h.extends_iff hC hY, few_iff h v hc hs hC]
  have hp : ∀ y, (Extends Φ ⟨Φ.F.root, .pending⟩ y ∧ Extends Φ y (node name Y) ∧
      2 * (D.participants.filter fun i => 1 < (D.held.filter fun y => y.signer = i).card ∨
        ∃ z ∈ D.support, z.signer = i ∧ ¬ Extends Φ y z.target ∧
          ¬ Extends Φ z.target y).card < sp.committeeSize) → ∃ C ∈ Φ.tree, C.root = y.root :=
    fun y hy => root_of_extends (a := ⟨Φ.F.root, .pending⟩) ⟨Φ.F, h.ok.rooted.1, rfl⟩ hy.1
  have hZi : In name Φ Z := h.down hY hZ.1.2.1 (block_le hZ.1.1)
  by_cases hf : Few committee m S Z
  · rw [h.deepest_is hp ⟨⟨hZi, (key Z hZi).2 ⟨hZ.1.1, hZ.1.2.1, hf⟩⟩, fun C hC => ?_⟩]
    · rfl
    · obtain ⟨h1, h2, h3⟩ := (key C hC.1).1 hC.2
      exact hZ.2 ⟨h1, h2, .inl h3⟩
  · have hr : Z = l.root := hZ.1.2.2.resolve_left hf
    rw [hr, h.root]
    generalize hd : Confirmation.deepest Φ _ = d
    cases d with
    | none => rfl
    | some x =>
      have h1 := (Confirmation.deepest_spec hd).1
      obtain ⟨C, rfl⟩ := h.place (onPayload := onPayload) (hp x h1)
      obtain ⟨h2, -, h3⟩ := (key C (hp _ h1)).1 h1
      exact absurd (hr ▸ few_down h.tree h2 h3) hf

/-- **What `unlock` writes.** Older locks, which are those of slots before `batch`, are given up as
far as half of the committee opposes them. The others move as in `live`. -/
theorem unlock_iff (h : Sees name slot A.holds A.sampled Φ l)
    (v : SameVotes name who Φ S D place) (hc : heard S.all ⊆ committee m)
    (hs : (committee m).ncard = sp.committeeSize) {L' : EpbsGoldilocks.Lock} :
    L' ∈ (AC.unlock sp A Φ t D batch).locks ↔ ∃ L ∈ A.locks, sp.slot t ≤ L.expiry ∧
      ∃ X Y Z : Place onPayload, In name Φ X ∧ node name X = L.target ∧
        IsGreatest {C | C ∈ l.cross ∧ C ≤ X} Y ∧
          (L.slot < batch ∧ Dest l committee m S Y Z ∨ batch ≤ L.slot ∧ Z = Y) ∧
            L' = { L with target := node name Z } := by
  classical
  unfold AC.unlock
  dsimp only
  rw [List.mem_map]
  constructor
  · rintro ⟨L₀, h0, rfl⟩
    obtain ⟨L, hL, hs', X, Y, hX, eX, hY, rfl⟩ := (live_iff h).1 h0
    have hYi := h.cross_in hY.1.1
    by_cases hb : L.slot < batch
    · obtain ⟨Z, hZ⟩ := dest_exists (committee := committee) (m := m) (S := S) h hYi
      refine ⟨L, hL, hs', X, Y, Z, hX, eX, hY, .inl ⟨hb, hZ⟩, ?_⟩
      rw [ite_eq_left hb, dest_eq h v hc hs hYi hZ]
    · exact ⟨L, hL, hs', X, Y, Y, hX, eX, hY, .inr ⟨not_lt.1 hb, rfl⟩, ite_eq_right hb⟩
  · rintro ⟨L, hL, hs', X, Y, Z, hX, eX, hY, hZ, rfl⟩
    refine ⟨{ L with target := node name Y }, (live_iff h).2 ⟨L, hL, hs', X, Y, hX, eX, hY, rfl⟩, ?_⟩
    have hYi := h.cross_in hY.1.1
    rcases hZ with ⟨hb, hZ⟩ | ⟨hb, rfl⟩
    · rw [ite_eq_left hb, dest_eq h v hc hs hYi hZ]
    · exact ite_eq_right hb.not_gt

/-- **What is left after `unlock`** is all of this. -/
theorem unlock_live (h : Sees name slot A.holds A.sampled Φ l)
    (v : SameVotes name who Φ S D place) (hc : heard S.all ⊆ committee m)
    (hs : (committee m).ncard = sp.committeeSize) {L' : EpbsGoldilocks.Lock} :
    L' ∈ AC.live sp (AC.unlock sp A Φ t D batch) Φ t ↔ ∃ L ∈ A.locks, sp.slot t ≤ L.expiry ∧
      ∃ X Y Z : Place onPayload, In name Φ X ∧ node name X = L.target ∧
        IsGreatest {C | C ∈ l.cross ∧ C ≤ X} Y ∧
          (L.slot < batch ∧ Dest l committee m S Y Z ∨ batch ≤ L.slot ∧ Z = Y) ∧
            L' = { L with target := node name Z } := by
  have h' : Sees name slot (AC.unlock sp A Φ t D batch).holds (AC.unlock sp A Φ t D batch).sampled
    Φ l := h
  have move : ∀ L₁, _ ↔ _ := fun L₁ => unlock_iff (batch := batch) (t := t) h v hc hs (L' := L₁)
  -- the place it moves to may be crossed, so `live` leaves it there
  have stay : ∀ {L : EpbsGoldilocks.Lock} {X Y Z : Place onPayload},
      IsGreatest {C | C ∈ l.cross ∧ C ≤ X} Y →
        (L.slot < batch ∧ Dest l committee m S Y Z ∨ batch ≤ L.slot ∧ Z = Y) →
          IsGreatest {C | C ∈ l.cross ∧ C ≤ Z} Z := by
    rintro L X Y Z hY (⟨-, hZ⟩ | ⟨-, rfl⟩)
    · exact ⟨⟨cross_down hY.1.1 hZ.1.1 hZ.1.2.1, le_rfl⟩, fun _ h => h.2⟩
    · exact ⟨⟨hY.1.1, le_rfl⟩, fun _ h => h.2⟩
  rw [live_iff h']
  constructor
  · rintro ⟨L₁, h1, -, X₁, Y₁, -, e1, hY₁, rfl⟩
    obtain ⟨L, hL, hs', X, Y, Z, hX, eX, hY, hZ, rfl⟩ := (move L₁).1 h1
    obtain rfl := h.node_inj e1
    obtain rfl := hY₁.unique (stay hY hZ)
    exact ⟨L, hL, hs', X, Y, _, hX, eX, hY, hZ, rfl⟩
  · rintro ⟨L, hL, hs', X, Y, Z, hX, eX, hY, hZ, rfl⟩
    have h1 := stay hY hZ
    exact ⟨_, (move _).2 ⟨L, hL, hs', X, Y, Z, hX, eX, hY, hZ, rfl⟩, hs', Z, Z,
      h.cross_in h1.1.1, rfl, h1, rfl⟩

/-! ## The same in the level -/

section Level

variable {locks : Set (Chain.Lock (Place onPayload))} {M : Chain.Lock (Place onPayload)}

omit [Finite V] in
/-- A lock with nowhere to go ends at the root or below it. -/
theorem pull_low (L' : Chain.Lock (Place onPayload))
    (h : ∀ C ∈ l.cross, ¬ C ≤ M.block) : (l.pull M L').block ≤ l.root := by
  have := highestUpTo_stays (stays := fun C => C ∈ l.cross ∧ C ≤ L'.block ∨ C ≤ l.root)
    (.inr bot_le) M.block
  exact this.resolve_left fun h1 => h _ h1.1 (highestUpTo_le _ _)

omit [Finite V] in
/-- A lock that is only pulled goes where `live` moves it. -/
theorem pull_stored {Y : Place onPayload} (hY : IsGreatest {C | C ∈ l.cross ∧ C ≤ M.block} Y) :
    (l.pull M M).block = Y :=
  highest_is ⟨⟨hY.1.2, .inl hY.1⟩, fun _ hC =>
    hC.2.elim (fun h1 => hY.2 ⟨h1.1, hC.1⟩) fun h1 => h1.trans hY.1.1.1⟩

/-- **A lock that is given up and pulled goes where `unlock` moves it.** -/
theorem pull_given (ht : Chain.Tree B) (fin : ({Y | Y ≤ M.block} : Set (Place onPayload)).Finite)
    {Y Z : Place onPayload} (hY : IsGreatest {C | C ∈ l.cross ∧ C ≤ M.block} Y)
    (hZ : Dest l committee m S Y Z) :
    (l.pull M (givingUp (fun _ A => A.ncard) committee m S M)).block = Z := by
  refine highest_is ⟨⟨hZ.1.2.1.trans hY.1.2, ?_⟩, fun C ⟨hC, h1⟩ => ?_⟩
  · refine hZ.1.2.2.elim (fun h1 => .inl ⟨cross_down hY.1.1 hZ.1.1 hZ.1.2.1, ?_⟩) fun h1 => .inr h1.le
    have hmem : Z ∈ {C | C ≤ M.block ∧ Few committee m S C} := ⟨hZ.1.2.1.trans hY.1.2, h1⟩
    obtain ⟨G, hG⟩ := greatest (fin.subset fun _ h => h.1) ⟨Z, hmem⟩ fun C hC E hE =>
      tree ht C E _ hC.1 hE.1
    change Z ≤ highestUpTo (Few committee m S) M.block
    rw [highest_is hG]
    exact hG.2 hmem
  · rcases h1 with ⟨h1, h2⟩ | h1
    swap
    · exact h1.trans hZ.1.1
    refine hZ.2 ⟨h1.1, hY.2 ⟨h1, hC⟩, ?_⟩
    change C ≤ highestUpTo (Few committee m S) M.block at h2
    by_cases hG : ∃ G, IsGreatest {C | C ≤ M.block ∧ Few committee m S C} G
    · obtain ⟨G, hG⟩ := hG
      rw [highest_is hG] at h2
      exact .inl (few_down ht h2 hG.1.2)
    · unfold highestUpTo at h2
      rw [dite_eq_right hG] at h2
      exact .inr (le_antisymm (h2.trans bot_le) h1.1)

end Level

/-! ## Where the walk starts -/

/-- **The same locks**: `old` are the locks of the level that a vote can move, and `new` the others.
Today's node may hold more, which are expired or not on its frame. And the level may hold more below
a lock of the node: it writes a slow lock on each place that the results extend, and the node only on
the highest one. -/
structure SameLocks (name : B → Nat) (Φ : Frame sp.n) (l : Limits (Place onPayload))
    (locks : List EpbsGoldilocks.Lock) (k batch : Nat)
    (old new : Set (Chain.Lock (Place onPayload))) : Prop where
  here : ∀ L ∈ locks, k ≤ L.expiry → (∃ C ∈ Φ.tree, C.root = L.target.root) →
    ∃ M, node name M.block = L.target ∧ (L.slot < batch ∧ M ∈ old ∨ batch ≤ L.slot ∧ M ∈ new)
  older : ∀ M ∈ old, l.root ≤ M.block → ∃ X, M.block ≤ X ∧ In name Φ X ∧
    ∃ L ∈ locks, k ≤ L.expiry ∧ L.slot < batch ∧ node name X = L.target
  newer : ∀ M ∈ new, l.root ≤ M.block → ∃ X, M.block ≤ X ∧ In name Φ X ∧
    ∃ L ∈ locks, k ≤ L.expiry ∧ batch ≤ L.slot ∧ node name X = L.target
  finite : ∀ M ∈ old, ({Y | Y ≤ M.block} : Set (Place onPayload)).Finite

omit [Finite V] [OrderBot B] in
/-- The anchor of today's node is the highest of its live locks, or the root. `T` can have places
below a live lock too. -/
theorem anchor_is (h : Sees name slot A.holds A.sampled Φ l) {T : Set (Place onPayload)}
    (h1 : ∀ Z ∈ T, Z ≤ l.root ∨ ∃ L ∈ AC.live sp A Φ t, ∃ X, Z ≤ X ∧ node name X = L.target)
    (h2 : ∀ L ∈ AC.live sp A Φ t, ∃ Z ∈ T, node name Z = L.target)
    (one : ∀ Y ∈ T, ∀ Z ∈ T, l.root ≤ Y → l.root ≤ Z → OneChain Y Z) :
    ∃ X, IsGreatest (insert l.root T) X ∧ In name Φ X ∧ node name X = AC.anchor sp A Φ t := by
  have live_in : ∀ {L} {Z : Place onPayload}, L ∈ AC.live sp A Φ t → node name Z = L.target → In name Φ Z :=
    fun hL e => let ⟨C, hC, e'⟩ := AC.live_root hL
      ⟨C, hC, e'.trans (congrArg Node.root e.symm)⟩
  have hin : ∀ Z ∈ T, l.root ≤ Z → In name Φ Z := fun Z hZ hr => (h1 Z hZ).elim
    (fun h3 => le_antisymm hr h3 ▸ h.root_in) fun ⟨L, hL, X, h3, e⟩ =>
      h.down (live_in hL e) h3 (block_le hr)
  obtain ⟨X, hX⟩ := greatest (S := {Z ∈ insert l.root T | l.root ≤ Z})
    (h.finite.subset fun Z hZ => hZ.1.elim (fun e => e ▸ h.root_in) fun h3 => hin Z h3 hZ.2)
    ⟨l.root, .inl rfl, le_rfl⟩ fun Y hY Z hZ => by
      rcases hY.1 with rfl | h3
      · exact .inl hZ.2
      rcases hZ.1 with rfl | h4
      · exact .inr hY.2
      exact one Y h3 Z h4 hY.2 hZ.2
  have hXi : In name Φ X := hX.1.1.elim (fun e => e ▸ h.root_in) fun h3 => hin X h3 hX.1.2
  refine ⟨X, ⟨hX.1.1, fun Z hZ => ?_⟩, hXi, ?_⟩
  · by_cases hr : l.root ≤ Z
    · exact hX.2 ⟨hZ, hr⟩
    · exact hZ.elim (fun e => absurd e.ge hr) fun h3 => (h1 Z h3).elim (·.trans hX.1.2)
        fun ⟨L, hL, Y, h4, e⟩ =>
          let ⟨Y', hY', e'⟩ := h2 L hL
          have h5 : Y' = Y := h.node_inj (e'.trans e.symm)
          h4.trans (hX.2 ⟨.inr (h5 ▸ hY'), h.root_le (live_in hL e)⟩)
  -- every live lock is up to `X`
  have up : ∀ L ∈ AC.live sp A Φ t, Extends Φ L.target (node name X) := fun L hL => by
    obtain ⟨Z, hZ, e⟩ := h2 L hL
    have hZi : In name Φ Z := let ⟨C, hC, e'⟩ := AC.live_root hL
      ⟨C, hC, e'.trans (congrArg Node.root e.symm)⟩
    rw [← e]
    exact (h.extends_iff hZi hXi).2 (hX.2 ⟨.inr hZ, h.root_le hZi⟩)
  have down : Extends Φ (AC.anchor sp A Φ t) (node name X) := by
    rcases AC.anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with h3 | ⟨L, hL, h3⟩
    · rw [h3, ← h.root]
      exact (h.extends_iff h.root_in hXi).2 hX.1.2
    · exact h3 ▸ up L hL
  refine extends_antisymm h.ok.finite h.ok.coherent.1 ?_ down
  rcases hX.1.1 with rfl | h3
  · rw [h.root]
    rcases AC.anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with h3 | ⟨L, hL, h3⟩
    · rw [h3]
    · obtain ⟨Z, -, e⟩ := h2 L hL
      have hZi : In name Φ Z := let ⟨C, hC, e'⟩ := AC.live_root hL
        ⟨C, hC, e'.trans (congrArg Node.root e.symm)⟩
      rw [← h3, ← e, ← h.root]
      exact (h.extends_iff h.root_in hZi).2 (h.root_le hZi)
  · rcases h1 X h3 with h4 | ⟨L, hL, Y, h4, e⟩
    · obtain rfl := le_antisymm h4 hX.1.2
      rcases AC.anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with h3 | ⟨L, hL, h3⟩
      · rw [h3, ← h.root]
      · obtain ⟨Z, -, e⟩ := h2 L hL
        have hZi : In name Φ Z := let ⟨C, hC, e'⟩ := AC.live_root hL
          ⟨C, hC, e'.trans (congrArg Node.root e.symm)⟩
        rw [← h3, ← e]
        exact (h.extends_iff h.root_in hZi).2 (h.root_le hZi)
    · obtain ⟨Y', hY', e'⟩ := h2 L hL
      obtain rfl : Y' = Y := h.node_inj (e'.trans e.symm)
      obtain rfl := h4.antisymm (hX.2 ⟨.inr hY', h.root_le (live_in hL e)⟩)
      rw [e]
      exact AC.extends_anchor h.ok.finite h.ok.coherent.1 (fun L' hL' => .inr (e ▸ up L' hL')) hL .refl

/-- **The walk of today's node starts at the highest lock of the level, or at the root.** The locks
are those after the votes `S` have moved them, inside the limits of the node. Any two of them are on
one chain, as in each run. -/
theorem anchor_start (h : Sees name slot A.holds A.sampled Φ l)
    (v : SameVotes name who Φ S D place) (hc : heard S.all ⊆ committee m)
    (hs : (committee m).ncard = sp.committeeSize)
    {old new : Set (Chain.Lock (Place onPayload))}
    (hL : SameLocks (sp := sp) name Φ l A.locks (sp.slot t) batch old new)
    (one : let T := Chain.Lock.block ''
        ((fun M => l.pull M (givingUp (fun _ A => A.ncard) committee m S M)) '' old ∪ l.store new)
      ∀ Y ∈ T, ∀ Z ∈ T, l.root ≤ Y → l.root ≤ Z → OneChain Y Z) :
    ∃ X, IsGreatest (insert l.root (Chain.Lock.block ''
        ((fun M => l.pull M (givingUp (fun _ A => A.ncard) committee m S M)) '' old ∪
          l.store new))) X ∧ In name Φ X ∧
      node name X = AC.anchor sp (AC.unlock sp A Φ t D batch) Φ t := by
  have h' : Sees name slot (AC.unlock sp A Φ t D batch).holds (AC.unlock sp A Φ t D batch).sampled
    Φ l := h
  have highest : ∀ {X : Place onPayload}, (∃ C ∈ l.cross, C ≤ X) →
      ∃ Y, IsGreatest {C | C ∈ l.cross ∧ C ≤ X} Y := fun {X} ⟨C, hC, hCX⟩ =>
    greatest (h.finite.subset fun C hC => h.cross_in hC.1) ⟨C, hC, hCX⟩ fun C hC E hE =>
      tree h.tree C E X hC.2 hE.2
  refine anchor_is h' ?_ ?_ one
  · rintro _ ⟨_, ⟨M, hM, rfl⟩ | ⟨M, hM, rfl⟩, rfl⟩
    all_goals
      by_cases h1 : ∃ C ∈ l.cross, C ≤ M.block
      swap
      · exact .inl (pull_low _ fun C hC h2 => h1 ⟨C, hC, h2⟩)
      have hr : l.root ≤ M.block := let ⟨C, hC, h2⟩ := h1
        hC.1.trans h2
      obtain ⟨Y, hY⟩ := highest h1
      right
    · obtain ⟨X, hMX, hX, L, h3, h4, h5, h6⟩ := hL.older M hM hr
      obtain ⟨Y', hY'⟩ := highest ⟨Y, hY.1.1, hY.1.2.trans hMX⟩
      have hYY := hY'.2 ⟨hY.1.1, hY.1.2.trans hMX⟩
      obtain ⟨Z, hZ⟩ := dest_exists (committee := committee) (m := m) (S := S) h (h.cross_in hY.1.1)
      obtain ⟨Z', hZ'⟩ := dest_exists (committee := committee) (m := m) (S := S) h (h.cross_in hY'.1.1)
      refine ⟨_, (unlock_live h v hc hs).2
        ⟨L, h3, h4, X, Y', Z', hX, h6, hY', .inl ⟨h5, hZ'⟩, rfl⟩, Z', ?_, rfl⟩
      rw [pull_given h.tree (hL.finite M hM) hY hZ]
      exact hZ'.2 ⟨hZ.1.1, hZ.1.2.1.trans hYY, hZ.1.2.2⟩
    · obtain ⟨X, hMX, hX, L, h3, h4, h5, h6⟩ := hL.newer M hM hr
      obtain ⟨Y', hY'⟩ := highest ⟨Y, hY.1.1, hY.1.2.trans hMX⟩
      refine ⟨_, (unlock_live h v hc hs).2
        ⟨L, h3, h4, X, Y', Y', hX, h6, hY', .inr ⟨h5, rfl⟩, rfl⟩, Y', ?_, rfl⟩
      rw [pull_stored hY]
      exact hY'.2 ⟨hY.1.1, hY.1.2.trans hMX⟩
  · intro L' hL'
    obtain ⟨L, h1, h2, X, Y, Z, hX, eX, hY, hZ, rfl⟩ := (unlock_live h v hc hs).1 hL'
    obtain ⟨M, h3, h4⟩ := hL.here L h1 h2 (let ⟨C, hC, e⟩ := hX
      ⟨C, hC, e.trans (congrArg Node.root eX)⟩)
    obtain rfl : M.block = X := h.node_inj (h3.trans eX.symm)
    rcases hZ with ⟨h5, hZ⟩ | ⟨h5, rfl⟩
    · have hM := (h4.resolve_right fun h6 => absurd h5 h6.1.not_gt).2
      exact ⟨_, ⟨_, .inl ⟨M, hM, rfl⟩, rfl⟩, congrArg _
        (pull_given h.tree (hL.finite M hM) hY hZ)⟩
    · have hM := (h4.resolve_left fun h6 => absurd h6.1 h5.not_gt).2
      exact ⟨_, ⟨_, .inr ⟨M, hM, rfl⟩, rfl⟩, congrArg _ (pull_stored hY)⟩

/-- **The same between votes**, when the limits move the locks and nothing else does. This is the
highest lock that `veto` looks at. -/
theorem anchor_stored (h : Sees name slot A.holds A.sampled Φ l)
    {locks : Set (Chain.Lock (Place onPayload))}
    (hL : SameLocks (sp := sp) name Φ l A.locks (sp.slot t) 0 ∅ locks)
    (one : ∀ Y ∈ Chain.Lock.block '' l.store locks, ∀ Z ∈ Chain.Lock.block '' l.store locks,
      l.root ≤ Y → l.root ≤ Z → OneChain Y Z) :
    ∃ X, IsGreatest (insert l.root (Chain.Lock.block '' l.store locks)) X ∧ In name Φ X ∧
      node name X = AC.anchor sp A Φ t := by
  refine anchor_is h ?_ ?_ one
  · rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    by_cases h1 : ∃ C ∈ l.cross, C ≤ M.block
    swap
    · exact .inl (pull_low _ fun C hC h2 => h1 ⟨C, hC, h2⟩)
    obtain ⟨C, hC, h2⟩ := h1
    have highest : ∀ {X : Place onPayload}, C ≤ X → ∃ Y, IsGreatest {C | C ∈ l.cross ∧ C ≤ X} Y :=
      fun {X} hX => greatest (h.finite.subset fun C hC => h.cross_in hC.1) ⟨C, hC, hX⟩
        fun C hC E hE => tree h.tree C E X hC.2 hE.2
    obtain ⟨Y, hY⟩ := highest h2
    obtain ⟨X, hMX, hX, L, h3, h4, -, h6⟩ := hL.newer M hM (hC.1.trans h2)
    obtain ⟨Y', hY'⟩ := highest (h2.trans hMX)
    refine .inr ⟨_, (live_iff h).2 ⟨L, h3, h4, X, Y', hX, h6, hY', rfl⟩, Y', ?_, rfl⟩
    rw [pull_stored hY]
    exact hY'.2 ⟨hY.1.1, hY.1.2.trans hMX⟩
  · intro L' hL'
    obtain ⟨L, h1, h2, X, Y, hX, eX, hY, rfl⟩ := (live_iff h).1 hL'
    obtain ⟨M, h3, h4⟩ := hL.here L h1 h2 (let ⟨C, hC, e⟩ := hX
      ⟨C, hC, e.trans (congrArg Node.root eX)⟩)
    obtain rfl : M.block = X := h.node_inj (h3.trans eX.symm)
    have hM := (h4.resolve_left fun h6 => h6.2.elim).2
    exact ⟨_, ⟨_, ⟨M, hM, rfl⟩, rfl⟩, congrArg _ (pull_stored hY)⟩

end Consensus.Layers.Slots.EpbsRules
end
