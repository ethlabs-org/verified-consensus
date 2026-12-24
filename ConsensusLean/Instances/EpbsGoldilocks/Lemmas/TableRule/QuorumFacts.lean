module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.OnRuns

public section

/-! # ePBS: the facts about the quorum rule

On a valid run without a hash collision, the bound on the tables in use gives what the proofs of
the regimes use about the quorum rule and the faulty validators: `QuorumFacts` for the healthy rows
and `FaultyFail` for the offline rows. Neither bounds the number of faulty validators. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks Goldilocks.TableRule FGProjection.RunCuts

variable {ep : EpbsParams} {M : Mechanism} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (hS : ep.quorum = M.quorum) (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
  (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
include hS hv hc

/-- **The quorum facts of a healthy run**, through every time `b`. -/
theorem epbs_quorumFacts (hM : M.HandsOver) {K : Advert} (hβ : K.params.β ≤ 1 / 3)
    (bound : FaultsBelow K M (epbsHost ep (pubOf E) hn) rho) (b : Time) :
    QuorumFacts (runTrace rho hn) (honestAt rho) b := by
  have L := epbs_link rho hn hv hc
  exact quorumFacts_of_tablesBelow hM (epbsHost_counts hS)
    L.local_ L.stores (fun _ _ _ hy hX => firstAccept_of_proposesAt rho hn hv hc hy hX)
    (L.tablesBelow hv hβ bound b)

/-- **The faulty validators are no quorum**, through every time `b`: what the offline rows use. -/
theorem epbs_faultyFail
    (bound : NoFaultyQuorum M (epbsHost ep (pubOf E) hn) rho) (b : Time) :
    FaultyFail (runTrace rho hn) (honestAt rho) b :=
  faultyFail_of_tablesShort (epbsHost_counts hS)
    ((epbs_link rho hn hv hc).tablesShort hv bound b)

end Consensus.EpbsGoldilocks
end
