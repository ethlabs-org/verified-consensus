module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.Spec.Dynamic.Correct
public import ConsensusLeanLayers.Optimistic.NodesBacked
public import ConsensusLeanLayers.Slots.Service
public import ConsensusLeanLayers.Slots.TodayRunRecovery

@[expose] public section

/-! # Runs of today's engine, for any quorum rule

The guarantees of `TodayRunSleepy`, `TodayRunHealthy` and `TodayRunFinal` are for a fixed validator
set: they count the faulty among all validators. All of them follow from less, and that also holds
while the set changes:

* **Sleepy, and through an outage**: the faulty alone are never enough (`NoneAlone`).
* **Healthy**: the four facts of the library about certificates (`Counted`), and what a healthy run
  asks of the network and of who is awake (`Dynamic.HealthyService`).

So each proof is done once, from these. For a fixed set they follow from the numbers, and for a set
that changes from the bound on the weight of the faulty. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **The faulty are never enough**: when an honest node first accepts a block, those faulty then
are no quorum for it, by the set that its chain gives. Who turns faulty later does not count. -/
def NoneAlone : Prop := FaultyFail (simTraceAt S rho hn) (honestKeysAt S rho) rho.horizon

/-- **The quorums of a healthy run.** The faulty are never enough, no two certificates disagree, and
blocks of one height with one entry count with one rule. Until time `till` the honest are enough. -/
structure Counted (till : Time := rho.horizon) : Prop where
  faulty : FaultyFail (simTraceAt S rho hn) (honestKeysAt S rho) rho.horizon
  pass : HonestPass (simTraceAt S rho hn) (honestKeysAt S rho) till
  agree : CertsAgree (simTraceAt S rho hn) (honestKeysAt S rho) rho.horizon
  entry : SameEntry (simTraceAt S rho hn) (honestKeysAt S rho) rho.horizon

variable {S} in
/-- Who is honest at the end of step `T`. -/
def honestBy (T : Nat) : Set V := {v | rho.point.HonestAt v (time E T)}

/-- **`LedRun` for any quorum rule**: nothing is said about how many are faulty. Everybody honest is
awake until time `till`, which is not before the heal point. Later nodes may sleep (`Service`). -/
structure ServiceRun (A : HealthyAssumptions S) (X : (healthyAdvert A).Idx) (gst : Time)
    (s₀ : Nat) (W till : Time) : Prop where
  service : Service (healthyAdvert A) rho W gst till
  led : LedOn (shapeLeaders S) (healthyAdvert A) rho .available X
    (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho .available X gst)
  reached : healFrom (healthyAdvert A) rho .available X gst ≤ till
  ready : readyFrom (healthyAdvert A) rho gst ≤ time E (4 * s₀)
  first : time E (4 * s₀) < readyFrom (healthyAdvert A) rho gst + 4 * E.ΔAC

end Consensus.Layers.Slots.TodayRun
end
