module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.HealedCoverSupply
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.CertsAgree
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
participation and committee faults through its bound; the certificate facts through the bound follow
from the faults, `quorumFacts_of_third`).

The modules that discharge the builders' supplier import this one directly (it is below
Continuation, in `Healing/Frontier`). -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation Blocks Shape

variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]

/-- **The high-source cover supplier of a healthy query**: for every reset record up to
`T ≤ Q.bound` inside the deep quarantine, with the drain of its reset `4Δ` before `T`, the
high-source cover through `Q.bound` (`healthy_high_source_cover_at`). -/
theorem healthy_query_cover_at [S.Stock] (Q : HealthyPreparationQueryAt S A V)
    {ΔF a T hold : Time}
    (hpT : Healing.Growing.ResetPremisesUpTo Q.trace Q.keys (runProposer S Q.run.2 Q.hn)
      (digestOf S Q.run.2) Q.gst ΔF a T (runCommittee S Q.run.2 Q.hn) (K S A).params.βK hold)
    (hT : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst T)
    (hdrain : Healing.drainTime Q.params a + 4 * Q.params.Δ ≤ T) (hTb : T ≤ Q.bound) :
    Healing.Growing.HighSourceCover Q.trace Q.keys Q.gst a Q.bound := by
  have hnc := noCollRun_simTraceAt S Q.run.2 Q.hn Q.valid Q.noCollision
  have hsvc := acResetService_of_psync_at S Q.run.2 Q.hn Q.valid hnc
    ((Model.sysOf_delivers_iff _ _ _ _).mp Q.healthy.1)
    (Obligations.releaseGapAt_of_assumptions A _ Q.hn) hpT.sync.deltaF
  obtain ⟨hfail, hagree⟩ := quorumFacts_of_third hpT.run.toLocalRun
    (healthy_preparation_faults_at Q.run Q.hn
      (by rw [goldilocksContract_params_eq]; norm_num [Params.standard]) Q.bound_le
      Q.healthy.2.1)
  exact Healing.Growing.healthy_high_source_cover_at hpT hT hdrain hTb hsvc
    (healthy_preparation_awake_at Q.run Q.hn Q.bound_le Q.healthy.2.1) hfail hagree
    (committeeFaultsUpTo_of_healthyOn S Q.run.2 Q.hn Q.valid Q.committeeHealthy)

/-- **The high-source cover supplier of a final query**, with the query's shared HS premises
through the horizon: for every reset record up to `T` within the horizon inside the deep
quarantine, with the drain of its reset `4Δ` before `T`, the high-source cover through the
horizon (`healthy_high_source_cover_at`). -/
theorem final_query_cover_at [S.Stock] (Q : FinalQueryAt S A V) {ΔF hold : Time}
    (hs : Healing.Growing.HSSharedUpTo Q.trace Q.keys (digestOf S Q.run.2) Q.gst ΔF
      Q.run.2.horizon hold)
    {a T : Time}
    (hpT : Healing.Growing.ResetPremisesUpTo Q.trace Q.keys (runProposer S Q.run.2 Q.hn)
      (digestOf S Q.run.2) Q.gst ΔF a T (runCommittee S Q.run.2 Q.hn) (K S A).params.βK hold)
    (hT : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst T)
    (hdrain : Healing.drainTime Q.params a + 4 * Q.params.Δ ≤ T) (hTb : T ≤ Q.run.2.horizon) :
    Healing.Growing.HighSourceCover Q.trace Q.keys Q.gst a Q.run.2.horizon := by
  obtain ⟨hfail, hagree⟩ := quorumFacts_of_third hpT.run.toLocalRun hs.faults
  exact Healing.Growing.healthy_high_source_cover_at hpT hT hdrain hTb hs.sync.toAC hs.awake
    hfail hagree (committeeFaultsUpTo_of_healthyOn S Q.run.2 Q.hn Q.valid Q.healthy.2.2.2)

end Consensus.Goldilocks.Obligations.Growing

end
