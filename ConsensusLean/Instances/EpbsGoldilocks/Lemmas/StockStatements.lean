module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts

public section

/-! # The premises of the regime proofs, from the trusted regimes

The regime proofs hold for any quorum rule and take the premises of `Lemmas/RegimePremises`. At the
stock rule the trusted regimes give them:

* `Healthy` gives `HealthyFor`, and `RunHealthy` in a clean run;
* `Sleepy` gives `RunSleepy` in a clean run;
* `DrainedAt` gives `DrainedFrom` at the trusted `resetHeight`. -/

namespace Consensus.EpbsGoldilocks
open Goldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {g : Time}

theorem healthyFor_of_healthy [ep.Stock] (hc : CleanRun r)
    (h : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r) :
    HealthyFor r g :=
  ⟨h.1, healthy_quorumFacts hc h, h.2.1.2, h.2.2.1, h.2.2.2⟩

theorem runHealthy_of_healthy [ep.Stock] (hc : CleanRun r)
    (h : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r) :
    RunHealthy r g :=
  ⟨hc, healthyFor_of_healthy hc h⟩

end Consensus.EpbsGoldilocks

end
