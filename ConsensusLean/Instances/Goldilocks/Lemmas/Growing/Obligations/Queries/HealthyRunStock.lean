module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.HealthyRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.CertsAgree
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run

public section

/-! # The healthy regime of a fixed validator set is a `HealthyRun` -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation Blocks Shape

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V]

/-- With the stock rule, the bound on the number of faulty validators gives the facts. -/
theorem HealthyRun.of_healthyOn [S.Stock] {K : Contract ProgressReq} (hβ : K.params.β ≤ 1 / 3)
    {run : (Sys (goldilocks S) V).Run} (hn : 1 ≤ Fintype.card V)
    (hv : (Sys (goldilocks S) V).Valid run) {g b : Time} (hb : b ≤ run.2.horizon)
    (sync : ((Sys (goldilocks S) V).log run).PSync ((Sys (goldilocks S) V).pt run) g)
    (on : ((Sys (goldilocks S) V).pt run).HealthyOn K.params.β g b)
    (fgDelay : run.1.ΔFG ≤ (K.params.fgDelay : Time) * run.1.ΔAC)
    (committee : ((Sys (goldilocks S) V).pt run).CommitteeHealthyOn
      ((shapeProgress (goldilocks S) V).toExternal.selected ((Sys (goldilocks S) V).pt run).env
        ((shapeProgress (goldilocks S) V).toExternal.ext run)) K.params.βK (max g 0) b) :
    HealthyRun K run hn g b := by
  have hrun := simTraceAt_goldilocksRun S run.2 hn hv
  have hf := healthy_preparation_faults_at run hn hβ hb on
  obtain ⟨hfail, hagree⟩ := quorumFacts_of_third hrun.toLocalRun hf
  exact ⟨sync, on.2, fgDelay, committee, hfail,
    fun y k X Y _ hk _ _ _ => honest_on_of_faults (hf _ (hrun.time_nonneg k) hk) _, hagree,
    sameEntry_stock _ _ _⟩

/-- The healthy regime of a fixed validator set, through the horizon. -/
theorem HealthyRun.of_healthy [S.Stock] {K : Contract ProgressReq} (hβ : K.params.β ≤ 1 / 3)
    {run : (Sys (goldilocks S) V).Run} (hn : 1 ≤ Fintype.card V)
    (hv : (Sys (goldilocks S) V).Valid run) {g : Time}
    (h : (Sys (goldilocks S) V).Healthy (shapeProgress (goldilocks S) V).toExternal K g run) :
    HealthyRun K run hn g run.2.horizon :=
  .of_healthyOn hβ hn hv le_rfl h.1 h.2.1 h.2.2.1 h.2.2.2

end Consensus.Goldilocks.Obligations.Growing

end
