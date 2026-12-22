module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty

public section

/-! # Guarantees of ePBS on every run: open proofs -/

namespace Consensus.EpbsGoldilocks
open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **No honest read lists a transaction twice** (`AlwaysRun.noRepeats`), for any quorum rule. -/
theorem epbs_noRepeats (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid) :
    ∀ c g, epbsSchema.output c = some g → ∀ v i, i ≤ rho.events.length →
      rho.point.HonestAt v (rho.cutTime i) → (rho.readIdx g v i).Nodup := by
  sorry

/-- **No validator is framed before its signature is forged** (`AlwaysRun.nonFraming`), for any
quorum rule. -/
theorem epbs_nonFraming (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid) :
    ∀ v d, rho.point.HonestAt v d →
      ¬ rho.Slashable (evidenceBy rho d) v ∨ rho.Forged v d := by
  sorry

end Consensus.EpbsGoldilocks
end
