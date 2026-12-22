module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.FinalMonotone
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Nested
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Invented
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Open

public section

/-! # Guarantees of ePBS on every run

`epbs_always` holds for every quorum rule, so also with dynasties, and for the form of
accountability that the rule gives. -/

namespace Consensus.EpbsGoldilocks
open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **The guarantees of ePBS on every run**, for any quorum rule, from its accountability. -/
theorem epbs_always (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid)
    {accountable : epbsSchema.Id → Prop}
    (h : ∀ g, epbsSchema.output .final = some g → accountable g ∨ rho.HashCollision) :
    AlwaysRun rho accountable where
  nested := Correct.epbs_nested rho
  finalMonotone := Correct.epbs_finalMonotone rho
  noRepeats := epbs_noRepeats rho hs
  noneInvented := epbs_noneInvented rho hs
  finalAccountable := h
  nonFraming := epbs_nonFraming rho hs

end Consensus.EpbsGoldilocks
end
