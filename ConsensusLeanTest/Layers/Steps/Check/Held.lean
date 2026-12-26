module
public import ConsensusLeanTest.Layers.Steps.Chain.HeldObligations
import Mathlib.Order.Bounds.Basic

public section

/-! # A check of the obligation about locks that move

Not part of the design and not measured. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Steps.Chain
variable {V B : Type} [PartialOrder B] [OrderBot B]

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

theorem movedBy_le {stays : Nat → B → Prop} (j : Nat) (X : B) {a b : Nat} (h : a ≤ b) :
    movedBy stays j X b ≤ movedBy stays j X a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (highestUpTo_le _ _).trans ih

theorem movedBy_eq {stays : Nat → B → Prop} {j : Nat} {X : B} : ∀ {i}, (∀ i' < i, stays (j + 1 + i') X) → movedBy stays j X i = X
  | 0, _ => rfl
  | i + 1, h => by rw [movedBy, movedBy_eq fun i' hi => h i' (by omega), highestUpTo_eq (h i (by omega))]

variable {rules : Set (Writer V B)} {stays : (Nat → Note V B) → Nat → B → Prop} {n : Nat → Note V B}

theorem mem_heldBy {s j : Nat} {Y : B} :
    (j, Y) ∈ heldBy rules stays n s ↔ j + 2 ≤ s ∧ ∃ w ∈ rules, s ≤ j + w.life ∧
      ∃ X ∈ w.writes n j (movingLocks rules stays n (j + 1)), Y = movedBy (stays n) j X (s - (j + 1)) := by
  rw [heldBy]
  exact exists_prop

omit [OrderBot B] in
theorem one_down (ht : Tree B) {X X' Y Y' : B} (h : OneChain X X') (h1 : Y ≤ X) (h2 : Y' ≤ X') : OneChain Y Y' :=
  h.elim (fun h => ht _ _ X' (h1.trans h) h2) fun h => ht _ _ X h1 (h2.trans h)

theorem movingLocking : MovingLocking := by
  intro V B _ _ rules stays k ht hw
  refine ⟨fun n s Y hY Y' hY' => ?_, fun n s Y ⟨j, hY⟩ => ?_⟩
  · obtain ⟨j, hY⟩ := hY
    obtain ⟨j', hY'⟩ := hY'
    wlog hle : j ≤ j' generalizing j j' Y Y'
    · exact (this Y' Y j' hY' j hY (by omega)).symm
    obtain ⟨h1, w, hr, h2, X, hX, rfl⟩ := mem_heldBy.1 hY
    obtain ⟨h1', w', hr', h2', X', hX', rfl⟩ := mem_heldBy.1 hY'
    have hl := (hw w hr).life
    have same : (∃ R, (n j).result = some R ∧ X' ≤ R) → OneChain (movedBy (stays n) j X (s - (j + 1))) (movedBy (stays n) j' X' (s - (j' + 1))) := by
      rintro ⟨R', hR', hXR'⟩
      obtain ⟨R, hR, hXR⟩ := (hw w hr).rests (by omega) n j _ X hX
      obtain rfl := Option.some.inj (hR.symm.trans hR')
      exact one_down ht (ht _ _ _ hXR hXR') (movedBy_le j X (Nat.zero_le _)) (movedBy_le j' X' (Nat.zero_le _))
    rcases hle.lt_or_eq with hlt | rfl
    · rcases (hw w' hr').fits n j' _ X' hX' with hf | hs
      · have := hf (movedBy (stays n) j X (j' + 1 - (j + 1))) ⟨j, mem_heldBy.2 ⟨by omega, w, hr, by omega, X, hX, rfl⟩⟩
        exact (one_down ht this (movedBy_le j' X' (Nat.zero_le _)) (movedBy_le j X (by omega))).symm
      · exact same (hs j (by omega) hle)
    · exact same ((hw w' hr').rests (by omega) n j _ X' hX')
  · obtain ⟨h1, w, hr, h2, X, hX, rfl⟩ := mem_heldBy.1 hY
    obtain ⟨R, hR, hXR⟩ := (hw w hr).rests (by omega) n j _ X hX
    have := (hw w hr).life
    exact ⟨j, h1, by omega, R, hR, (movedBy_le j X (Nat.zero_le _)).trans hXR⟩

end Consensus.Layers.Steps.Chain
end
