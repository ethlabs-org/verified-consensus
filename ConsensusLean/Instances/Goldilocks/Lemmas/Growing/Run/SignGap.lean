module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The signing gap of responsive signing

Signing at every public time has signing gap `0` (`signGapAt_true`). -/

namespace Consensus.Goldilocks

/-- Responsive signing (every public time) has signing gap `0`. -/
theorem signGapAt_true (P : Params) (t₀ : Time) : SignGapAt P (fun _ _ => true) 0 t₀ := by
  intro y t _
  have hΔ := P.hΔ
  refine ⟨t + (-t) % P.Δ, ?_, ?_, ⟨-((-t) / P.Δ), ?_⟩, rfl⟩
  · linarith [Int.emod_nonneg (-t) hΔ.ne']
  · push_cast; linarith [Int.emod_lt_of_pos (-t) hΔ]
  · linarith [Int.emod_add_mul_ediv (-t) P.Δ]

end Consensus.Goldilocks
