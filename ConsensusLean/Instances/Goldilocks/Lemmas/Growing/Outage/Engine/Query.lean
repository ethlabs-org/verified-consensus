module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.ReceiverService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.PoolDelivery
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Service
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Service
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Window
import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Induction
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Transport
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Reads
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.NonfinalSuppliers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageArmingSteps
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Trace

public section

/-! # Outage engine part under growing faults: the query's network inputs

`OutageQueryAt` (`Obligations/Growing/Queries/Defs`) packages a valid collision-free engine run
and its outage premise, with no constant-fault field: the trace is `simTraceAt` and the honest set
is `honestKeysAt` (the keys uncompromised at each time).

* `outage_pre_service_at`: the finite Sleepy service through the outage start, saturating at
  the engine horizon;
* `outage_psync_at`: the engine's partial synchrony from the outage stop;
* `outage_postStopService_at`: post-stop service on the canonical trace. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation
open Blocks Shape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]

/-- A call of the trace is at or before the engine horizon. -/
theorem OutageQueryAt.call_le_horizon (Q : OutageQueryAt S A V) {y : Fin (Fintype.card V)}
    {j : Nat} (hj : Q.trace.IsCall y j) : Q.trace.time j ≤ Q.run.2.horizon := by
  obtain ⟨l, hl⟩ := hj
  exact simTraceAt_labelled_time_le S Q.run.2 Q.hn Q.valid (by rw [hl.2]; simp)

/-- **Pre-outage service through the start**, saturating at the finite engine horizon: only
labelled recipient cuts require service. -/
theorem outage_pre_service_at (Q : OutageQueryAt S A V) :
    Compose.Growing.SleepyServiceBefore Q.trace Q.keys Q.params.Δ Q.start := by
  let b := min Q.start Q.run.2.horizon
  have h0 : Q.run.2.log.SyncUntil Q.run.2.point Q.start :=
    (Model.sysOf_delivers_iff _ _ _).mp Q.outage.net.1
  have hnet : Q.run.2.log.SyncUntil Q.run.2.point b :=
    CommLog.Delivers.reindex h0 (f := id) (fun _ => le_rfl) (fun _ => rfl)
      (min_le_left _ _)
  have service := sleepyServiceBefore_of_syncUntil_at S Q.run.2 Q.hn Q.valid
    (noCollRun_simTraceAt S Q.run.2 Q.hn Q.valid Q.noCollision)
    (min_le_right Q.start Q.run.2.horizon) hnet
  refine ⟨service.deltaF, ?_, ?_, ?_⟩
  · intro x i m hx hi h0 y j l hy hj hb hd
    exact service.message x i m hx hi h0 y j l hy hj
      (le_min hb (hd.trans (Q.call_le_horizon ⟨_, Compose.projAC_callAt.mp hj⟩))) hd
  · intro x i B hx hi h0 y j l hy hj hb hd hF
    exact service.acRelay x i B hx hi h0 y j l hy hj
      (le_min hb (hd.trans (Q.call_le_horizon ⟨_, Compose.projAC_callAt.mp hj⟩))) hd hF
  · intro x i B hx hi h0 y j hy hj hb hd hF
    exact service.relay x i B hx hi h0 y j hy hj
      (le_min hb (hd.trans (Q.call_le_horizon hj))) hd hF

/-- PSync from the outage's stop on the engine log. -/
private theorem outage_psync_at
    (Q : OutageQueryAt S A V) : Q.run.2.log.PSync Q.run.2.point Q.stop :=
  (Model.sysOf_delivers_iff _ _ _).mp Q.outage.net.2

/-- Post-stop service on the query's canonical node trace. -/
theorem outage_postStopService_at (Q : OutageQueryAt S A V) :
    Generic.PostStopService Q.trace Q.keys Q.stop :=
  postStopService_of_psync_at S Q.run.2 Q.hn Q.valid
    (noCollRun_simTraceAt S Q.run.2 Q.hn Q.valid Q.noCollision) (outage_psync_at Q)

end Consensus.Goldilocks.Obligations.Growing

end
