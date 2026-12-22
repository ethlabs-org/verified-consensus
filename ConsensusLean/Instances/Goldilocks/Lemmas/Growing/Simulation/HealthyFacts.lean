module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.HealthyRun
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.EngineTransport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.HealthyRunStock

public section

/-! # `HealthyFacts` of the Goldilocks run map -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape Blocks Shape Generic Obligations.Growing

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {K : Contract ProgressReq} {E : Env V}
  {rho : Model.Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}
  {hv : rho.ExecutionValid} {g : Time}

/-- `HealthyFacts` of the run map are `HealthyRun` through the horizon, for any quorum rule. -/
theorem healthyFacts_iff :
    HealthyFacts (goldilocksRunMap S rho hn hv) K g ↔
      Obligations.Growing.HealthyRun K ⟨E, rho⟩ hn g rho.horizon := by
  constructor
  · intro h
    have q := h.quorum
    rw [goldilocksRunMap_trace, goldilocksRunMap_honest] at q
    exact ⟨h.sync, h.awake, h.slow, h.committee, q.faulty, q.pass, q.agree, q.entry⟩
  · intro h
    refine ⟨h.sync, h.awake, h.slow, h.committee, ?_⟩
    rw [goldilocksRunMap_trace, goldilocksRunMap_honest]
    exact ⟨h.faulty, h.pass, h.agree, h.entry⟩

/-- **At the stock rule, the healthy regime gives `HealthyFacts`.** -/
theorem goldilocks_healthyFacts [S.Stock] (hβ : K.params.β ≤ 1 / 3)
    (h : (Sys (goldilocks S) V).Healthy (shapeProgress (goldilocks S) V).toExternal K g ⟨E, rho⟩) :
    HealthyFacts (goldilocksRunMap S rho hn hv) K g :=
  healthyFacts_iff.2 (.of_healthy (run := ⟨E, rho⟩) hβ hn hv h)

end Consensus.Goldilocks.Simulation

end
