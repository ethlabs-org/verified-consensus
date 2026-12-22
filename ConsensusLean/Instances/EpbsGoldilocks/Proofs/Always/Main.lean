module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Accountable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.FinalMonotone
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Nested
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Invented
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
import ConsensusLean.Lemmas.Blocks.NoRepeats
import ConsensusLean.Lemmas.Model.Alone
import ConsensusLean.Lemmas.Model.OneRun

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
    AlwaysRun rho (epbsTxs ep (pubOf E)) accountable where
  nested := Correct.epbs_nested rho
  finalMonotone := Correct.epbs_finalMonotone rho
  noRepeats _ _ _ _ _ _ _ := Blocks.nodup_eraseDups _
  noneInvented := epbs_noneInvented rho hs
  finalAccountable := h
  nonFraming _ _ := nonFraming_of (nonFraming_of_system Correct.nonFraming_unrestricted) hs

end Consensus.EpbsGoldilocks
end
