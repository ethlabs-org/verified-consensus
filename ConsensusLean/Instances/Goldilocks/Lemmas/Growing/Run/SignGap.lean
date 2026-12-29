module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The signing gap at a public time

`SignGapAt` gives a signing time in `[t, t + (G + 1) · Δ)`; from a public `t` the signing time is
in `[t, t + G · Δ]` (`SignGapAt.of_public`). -/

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
