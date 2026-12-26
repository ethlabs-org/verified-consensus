module
public import ConsensusLeanTest.Layers.Chain.Move
import Mathlib.Order.Bounds.Basic

public section

/-! # Moving back

Not part of the design and not measured. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Chain
variable {B : Type} [PartialOrder B] [OrderBot B]

theorem highestUpTo_le (stays : B → Prop) (X : B) : highestUpTo stays X ≤ X := by
  unfold highestUpTo
  split
  · rename_i h; exact h.choose_spec.1.1
  · exact bot_le

theorem highestUpTo_eq {stays : B → Prop} {X : B} (h : stays X) : highestUpTo stays X = X := by
  have hX : IsGreatest {C | C ≤ X ∧ stays C} X := ⟨⟨le_rfl, h⟩, fun _ h => h.1⟩
  unfold highestUpTo
  rw [dite_eq_left ⟨X, hX⟩]
  exact IsGreatest.unique (Exists.choose_spec (⟨X, hX⟩ : ∃ C, IsGreatest {C | C ≤ X ∧ stays C} C)) hX

theorem highestUpTo_stays {stays : B → Prop} (h : stays ⊥) (X : B) : stays (highestUpTo stays X) := by
  unfold highestUpTo
  split
  · rename_i h; exact h.choose_spec.1.2
  · exact h

theorem highestUpTo_twice (stays : B → Prop) (X : B) : highestUpTo stays (highestUpTo stays X) = highestUpTo stays X := by
  by_cases h : ∃ C, IsGreatest {C | C ≤ X ∧ stays C} C
  · refine highestUpTo_eq ?_
    unfold highestUpTo
    rw [dite_eq_left h]
    exact h.choose_spec.1.2
  · have e : highestUpTo stays X = ⊥ := dite_eq_right h
    rw [e]
    exact le_bot_iff.1 (highestUpTo_le _ _)

theorem backTo_le (stays : B → Prop) (L : Lock B) : (L.backTo stays).block ≤ L.block ∧ (L.backTo stays).last = L.last :=
  ⟨highestUpTo_le _ _, rfl⟩
theorem backTo_eq {stays : B → Prop} {L : Lock B} (h : stays L.block) : (L.backTo stays).block = L.block := highestUpTo_eq h

end Consensus.Layers.Chain
end
