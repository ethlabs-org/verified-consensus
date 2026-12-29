module
public import ConsensusLeanLayers.Combined.TodayChange
import ConsensusLeanLayers.Check.Small
public import ConsensusLeanLayers.Check.TodayFinalityRun

public section

/-! # A run in which the validator set changes

Not part of the design and not measured. It is the run of `Check/TodayFinalityRun` with a second
validator, `false`. Both are needed for the blocks up to the 6th. This one justifies block 3, and
from it on only `true` has weight. Block 9 finalizes block 3. The other validator turns faulty when
all nodes have block 6, and then votes for block 1 in a height that it voted to finalize with
block 0. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Today.Changes
open Chain Finality Framed Grows

@[expose] def live (t : Nat) : Set Bool := {v | v = true ∨ t ≤ 25}
@[expose] def against : FinalityVote Nat := ⟨1, 1, true, none⟩
@[expose] def on (b : Nat) : Set (Bool × FinalityVote Nat) :=
  {x | (∃ j, 3 * j + 3 ≤ b ∧ x.2 = Grows.cast j ∧ (x.1 = true ∨ 3 * j + 3 ≤ 6)) ∨ 7 ≤ b ∧ x = (false, against)}
@[expose] def weigh (b : Nat) (v : Bool) : Nat := if v = true ∨ b < 6 then 1 else 0
@[expose] def sets (b : Nat) : Set (Bool → Nat) := {weigh b}
abbrev tested : Nat → Set Bool → Prop := ValidatorSet.twoThirdsOfEach sets

theorem fine : Fine true live on where
  here _ := Or.inl rfl
  less _ _ h _ := Or.imp_right h.trans
  puts _ j _ hu h := Or.inl ⟨j, h, rfl, hu.imp_right fun hu => by omega⟩
  own t u hu b hb x hx := by
    unfold hi at hb
    rcases hx with ⟨j, h1, h2, -⟩ | ⟨h1, h2⟩
    · exact ⟨j, h1, h2⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rcases hu with hu | hu
      · cases hu
      · omega

open Classical in
theorem weigh_eq (b : Nat) (S : Set Bool) : weight (weigh b) S = (if true ∈ S then 1 else 0) + if false ∈ S ∧ b < 6 then 1 else 0 := by
  rw [weight_eq, show S.toFinite.toFinset = Finset.univ.filter (· ∈ S) by ext; simp, Finset.sum_filter, Fintype.sum_bool]
  by_cases h : false ∈ S <;> simp [weigh, h]

theorem tested_iff {b : Nat} {S : Set Bool} : tested b S ↔ true ∈ S ∧ (b < 6 → false ∈ S) := by
  have h : tested b S ↔ 2 * weight (weigh b) Set.univ ≤ 3 * weight (weigh b) S :=
    ⟨fun h => h.2 _ rfl, fun h => ⟨⟨_, rfl⟩, fun _ hw => by obtain rfl := hw; exact h⟩⟩
  rw [h, weigh_eq, weigh_eq]
  by_cases h1 : true ∈ S <;> by_cases h2 : false ∈ S <;> by_cases h3 : b < 6 <;> simp [h1, h2, h3]

theorem enough : Enough true on ((record on).byChain tested) where
  needs _ _ := fun ⟨_, _, _, h⟩ => (tested_iff.1 h).1
  leave b j h := ⟨fun a ha => by have ha : a < 3 * j := ha; change a / 3 + 1 < 3 * j / 3 + 1; omega, 3 * j + 6, Nat.le_add_right _ _,
    tested_iff.2 ⟨⟨_, Or.inl ⟨j, h, rfl, Or.inl rfl⟩, rfl, rfl⟩, fun h => by omega⟩⟩
  final b j h1 h := ⟨fun a ha => by have ha : a < 3 * j - 3 := ha; change a / 3 + 1 < (3 * j - 3) / 3 + 1; omega, 3 * j + 6, by change 3 * j - 3 ≤ 3 * j + 6; omega,
    tested_iff.2 ⟨⟨_, Or.inl ⟨j, h, rfl, Or.inl rfl⟩, cast_final.2 ⟨h1, rfl⟩⟩, fun h => by omega⟩⟩

theorem sole : (record on).Sole justified ((record on).byChain tested) := by
  intro b b' h T T' hb hd
  obtain ⟨h1, h2⟩ := final.1 hb
  obtain ⟨j, -, h3⟩ := decided fine enough hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  obtain ⟨h4, rfl⟩ := Prod.mk.inj h3
  omega

/-- **The one who left offends**: it votes against what it voted to finalize. -/
theorem offends : (record on).Offends false :=
  ⟨6, 7, 1, 0, 1, by decide, ⟨Grows.cast 1, Or.inl ⟨1, by omega, rfl, Or.inr (by omega)⟩, rfl⟩, against, Or.inr ⟨le_rfl, rfl⟩, rfl, rfl⟩

theorem leaves : LeavesAndFails (run true live) (record on) justified live sets false 25 2 3 5 6 9 where
  next := Order.covBy_add_one 5
  first := rfl
  needed _ h := (tested_iff.1 h).2 (by omega)
  gone a ha w hw := by
    obtain rfl := hw
    have ha : 6 ≤ a := ha
    exact ite_eq_right fun h => h.elim nofun fun h => by omega
  known := ⟨true, by change 6 ≤ hi 25; decide⟩
  before := Or.inr le_rfl
  after h := h.elim nofun fun h => by omega
  above := by omega
  final := rfl

end Changes

/-- **A validator leaves, turns faulty, and what it voted for becomes final.** -/
theorem changeHappens : ChangeHappens :=
  ⟨Bool, Nat, inferInstance, inferInstance, inferInstance, 2, 2, Grows.com true, id, Grows.run true Changes.live, Grows.record Changes.on, Grows.justified, Grows.K, Changes.live, Grows.e Changes.on, Changes.sets, 0, 1, 5, 5,
    le_rfl, le_rfl, by omega, by decide, by decide, by decide, le_rfl, le_rfl, Grows.backedRuns Changes.fine Changes.enough,
    Grows.backedGrowing Changes.fine Changes.enough (fun _ _ h => (Changes.tested_iff.1 h).1) fun s _ h => Changes.tested_iff.2 ⟨h (Or.inl rfl), fun hs => h (Or.inr (by omega))⟩,
    Grows.renewed Changes.fine, fun s _ => Grows.leads s, Changes.sole, by
      have h : 0 < {v | (Grows.record Changes.on).Offends v}.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨false, Changes.offends⟩
      rw [show Nat.card Bool = 2 by simp]
      omega, false, 25, 2, 3, 5, 6, 9, Changes.leaves⟩

end Consensus.Layers.Today

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Today.changeHappens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Today.changeHappens
end
