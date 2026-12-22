module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Generic/HealingRounds.lean`
* `Generic/HealingEdges.lean`
-/

public section

/-! # Fault margins and deadline arithmetic on the healing grid -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks
open Goldilocks.Generic

/-- Arithmetic form of the report-time shift, including its zero case. -/
theorem shiftDelay_eq_add (P : Goldilocks.Params) (d : Nat) (t : Time) :
    shiftDelay P d t = t + (d : Time) * P.Δ := by
  cases d with
  | zero => simp [shiftDelay]
  | succ d => rfl

/-- Shifting both deadline endpoints preserves their order. -/
theorem shiftDelay_le {P : Goldilocks.Params} (d : Nat) {t t' : Time} (h : t ≤ t') :
    shiftDelay P d t ≤ shiftDelay P d t' := by
  simp only [shiftDelay_eq_add, add_le_add_iff_right, h]

/-- Advancing `d` slots on the four-delay grid adds `4Δ · d` to the slot time. -/
private theorem grid_span {P : Goldilocks.Params}
    (hgrid : ∀ s : Nat, P.slotTime s = (s : Time) * (4 * P.Δ))
    (s d : Nat) : P.slotTime (s + d) = P.slotTime s + 4 * P.Δ * (d : Time) := by
  rw [hgrid, hgrid]
  push_cast
  ring

/-- On the four-delay grid `t_s = s · 4Δ`, the timeout inequality at every slot is the numerical
bound `6Δ + ΔF ≤ 4Δ · δt`. -/
theorem timeout_grid_equation {P : Goldilocks.Params} (ΔF : Time)
    (hgrid : ∀ s : Nat, P.slotTime s = (s : Time) * (4 * P.Δ)) :
    (∀ s, P.slotTime s + 6 * P.Δ + ΔF ≤ P.slotTime (s + P.δt)) ↔
      6 * P.Δ + ΔF ≤ 4 * P.Δ * (P.δt : Time) := by
  constructor
  · intro h
    linarith [h 0, grid_span hgrid 0 P.δt]
  · intro h s
    linarith [grid_span hgrid s P.δt]

/-- On the four-delay grid every slot is `4Δ` long. -/
theorem slotLen_of_grid {P : Goldilocks.Params}
    (hgrid : ∀ s : Nat, P.slotTime s = (s : Time) * (4 * P.Δ)) :
    ∀ s, P.slotTime s + 4 * P.Δ ≤ P.slotTime (s + 1) := fun s => by
  simp only [grid_span hgrid s 1, Nat.cast_one, mul_one, le_refl]

end Consensus.ProtocolBlocks

end
