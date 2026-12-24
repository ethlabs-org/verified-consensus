module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.HealedCoverSupply
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HSSharedOfQuery
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunTransport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CommitteeFaults
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.PSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs

public section

/-! # The high-source cover of a healthy query

The cover supplier that the reset-record builders take (`resetPremisesUpTo_of_reset_cover_at`'s
`hcover`), for a healed-safety query `Q`: from a reset record up to `T ≤ Q.bound` inside the deep
quarantine with the drain `4Δ` before `T`, the high-source cover through `Q.bound`
(`healthy_query_cover_at`, by `healthy_high_source_cover_at` with the query's partial synchrony,
participation, committee faults and certificate facts through its bound).

The modules that discharge the builders' supplier import this one directly (it is below
Continuation, in `Healing/Frontier`). -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation Blocks Shape

variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]

/-- Fewer than half of each slot committee of a healthy query's run is faulty. -/
private theorem query_committeeHalf (Q : HealthyPreparationQueryAt S A V) :
    Healing.Growing.CommitteeHalfUpTo Q.trace Q.keys
      (Generic.dictOfTime Q.params (runCommittee S Q.run.2 Q.hn)) Q.gst Q.bound :=
  .of_faults (runCommittee_facts S Q.run.2 Q.hn Q.valid
      (noCollRun_simTraceAt S Q.run.2 Q.hn Q.valid Q.noCollision))
    (S.committeeSize_pos (Model.pubOf Q.run.1) Q.hn)
    (by rw [goldilocksContract_params_eq]; exact le_rfl)
    (committeeFaultsUpTo_of_healthyOn S Q.run.2 Q.hn Q.valid Q.healthy.committee)

/-- **The high-source cover supplier of a healthy query**: for every reset record up to
`T ≤ Q.bound` inside the deep quarantine, with the drain of its reset `4Δ` before `T`, the
high-source cover through `Q.bound` (`healthy_high_source_cover_at`). -/
theorem healthy_query_cover_at (Q : HealthyPreparationQueryAt S A V)
    {a T : Time}
    (hpT : Healing.Growing.ResetPremisesUpTo Q.trace Q.keys (runProposer S Q.run.2 Q.hn)
      (digestOf S Q.run.2) Q.gst a T)
    (hT : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst T)
    (hdrain : Healing.drainTime Q.params a + 4 * Q.params.Δ ≤ T) (hTb : T ≤ Q.bound) :
    Healing.Growing.HighSourceCover Q.trace Q.keys Q.gst a Q.bound := by
  have hnc := noCollRun_simTraceAt S Q.run.2 Q.hn Q.valid Q.noCollision
  have hsvc := acResetService_of_psync_at S Q.run.2 Q.hn Q.valid hnc
    ((Model.sysOf_delivers_iff _ _ _).mp Q.healthy.sync)
  exact Healing.Growing.healthy_high_source_cover_at hpT hT hdrain hTb hsvc
    (healthy_preparation_awake_at Q.run Q.hn Q.bound_le Q.healthy.awake) Q.healthy.faulty
    Q.healthy.agree
    (query_committeeHalf Q)

/-- **The high-source cover supplier of a final query**, with the query's shared HS premises
through the horizon: for every reset record up to `T` within the horizon inside the deep
quarantine, with the drain of its reset `4Δ` before `T`, the high-source cover through the
horizon (`healthy_high_source_cover_at`). -/
theorem final_query_cover_at (Q : FinalQueryAt S A V) {ΔF hold : Time}
    (hs : Healing.Growing.HSSharedUpTo Q.trace Q.keys (digestOf S Q.run.2) Q.gst ΔF
      Q.run.2.horizon hold)
    {a T : Time}
    (hpT : Healing.Growing.ResetPremisesUpTo Q.trace Q.keys (runProposer S Q.run.2 Q.hn)
      (digestOf S Q.run.2) Q.gst a T)
    (hT : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst T)
    (hdrain : Healing.drainTime Q.params a + 4 * Q.params.Δ ≤ T) (hTb : T ≤ Q.run.2.horizon) :
    Healing.Growing.HighSourceCover Q.trace Q.keys Q.gst a Q.run.2.horizon := by
  exact Healing.Growing.healthy_high_source_cover_at hpT hT hdrain hTb hs.sync.toAC hs.awake
    Q.healthy.faulty Q.healthy.agree
    (query_committeeHalf Q.toPreparation)

end Consensus.Goldilocks.Obligations.Growing

end
