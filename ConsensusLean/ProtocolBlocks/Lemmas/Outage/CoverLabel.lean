module
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The label whose update is the first after an outage starts -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The cover label of an outage start `b₀`: the label whose update `t_j + 6Δ` is the first
after `b₀` (archive `coverLabel` for `b₀ ≥ 6Δ`). -/
def coverLabel (sp : ACParams) (b₀ : Time) : Nat := sp.slot (b₀ - 2 * sp.Δ)

theorem coverLabel_eq (sp : ACParams) (b₀ : Time) :
    coverLabel sp b₀ = sp.slot (b₀ - 2 * sp.Δ) := by rfl

/-- The cover gates: the update of `j₀ − 1` is by `b₀`, that of `j₀` after it. -/
theorem coverLabel_gates {b₀ : Time} (hb : 2 * sp.Δ ≤ b₀) :
    sp.ts (coverLabel sp b₀) + 2 * sp.Δ ≤ b₀ ∧ b₀ < sp.ts (coverLabel sp b₀) + 6 * sp.Δ := by
  have hu : 0 ≤ b₀ - 2 * sp.Δ := by linarith
  have h1 := (ProtocolBlocks.ts_le_iff_le_slot sp hu (coverLabel sp b₀)).2 le_rfl
  have h2 : ¬ sp.ts ((coverLabel sp b₀ : Int) + 1) ≤ b₀ - 2 * sp.Δ := fun h => by
    have := (ProtocolBlocks.ts_le_iff_le_slot sp hu _).1 h
    rw [coverLabel_eq] at this
    omega
  simp only [ACParams.ts] at h1 h2 ⊢
  constructor <;> linarith

end Consensus.ProtocolBlocks

end
