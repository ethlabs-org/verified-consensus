module
public import ConsensusLean.Spec.Model.Run
public import ConsensusLean.Spec.Problem.Network

@[expose] public section

/-! # Conditions (L1)

Conditions on runs speak about the environment, the run data, and what the engine did
(ticks, releases, accepted arrivals, restarts). Only an accepted arrival (`Run.accepts`) enters the
protocol's total `process` handler and the log, whatever the recipient holds; buffering and
admission of accepted objects belong to the protocol. The schedule and sleep rules constrain the
events that nodes act on (`Run.events`), not the arrivals that they discard. Participation
(readiness, majorities, fault bounds) is environment vocabulary, defined once in L0
(`Consensus.EnvPoint`) and applied to `Run.point`. -/

namespace Consensus.Model

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    {E : Env V}

namespace Run

variable (rho : Run F E)

/-- **The signature of `u` was forged by time `d`**: a node accepted, by `d`, an object that
contains, at any depth, an object with the signature of `u`, at a time when `u` was honest, and `u`
had not released exactly that object at an earlier event. On a run that follows the rules, the
accepting node is honest then. What counts is whether `u` is honest when the object is accepted, not
when it was signed: a key compromised by then signs anything, including objects that claim an
earlier slot or role, so a faulty validator cannot cause this by signing. What `u` released while
honest keeps its provenance after `u` is compromised. -/
def Forged (u : V) (d : Time) : Prop :=
  ∃ (i : Nat) (w : V) (o o' : (protoOf F E).Object) (t : Time),
    rho.events[i]? = some (Event.deliver w o t) ∧ t ≤ d ∧ Obj.Contains o o' ∧
      rho.signerOf o' = some u ∧ u ∉ rho.faultyAt t ∧
      ¬ ∃ (j : Nat) (t' : Time), j < i ∧ rho.SendsAt u j t' ∧ o' ∈ rho.releasesAt j

/-- Some signature was forged in the run. -/
def Forgery : Prop := ∃ u, rho.Forged u rho.horizon

/-- The run's selection is admissible for every role. -/
def SelValid : Prop := (protoOf F E).SelAdmits rho.sel

/-- **The rules of a run**: its schedule, sleep and an admissible selection. They say what a run is.
They assume nothing about signatures, the hash function, the network or how many validators are
faulty.

Schedule: events are in time order, finite, and each at a node honest at the
event's time; every node honest and awake at an integer time of `[0, horizon]`
ticks there (unit ticks). From its compromise on, a node has no engine events:
what it does is adversarial injection (deliveries of the objects its key signs);
its engine state stays where it was and is no longer a read of the property
table. Compromise is neither a wake nor a restart and removes nothing from
another node's `seen`. Sleep: an asleep node has no events; a node that wakes
after time 0 and by the horizon, and is honest then, restarts at that time, and
no node restarts at any other time. Selection: every role is held by an admissible set of keys,
fixed before the run. -/
structure StructuralValid : Prop where
  -- Schedule.
  horizon_nonneg : 0 ≤ rho.horizon
  sorted : rho.events.Pairwise Event.keyLe
  nodup : rho.events.Nodup
  in_horizon : ∀ e ∈ rho.events, 0 ≤ e.time ∧ e.time ≤ rho.horizon
  honest_only : ∀ e ∈ rho.events, e.node ∉ rho.faultyAt e.time
  tick_total : ∀ v t, 0 ≤ t → t ≤ rho.horizon → v ∉ rho.faultyAt t →
    E.awake v t = true → Event.tick v t ∈ rho.events
  -- Sleep.
  tick_awake : ∀ v t, Event.tick v t ∈ rho.events → E.awake v t = true
  deliver_awake : ∀ v o t, Event.deliver v o t ∈ rho.events → E.awake v t = true
  restart_at_wake : ∀ v t, Event.restart v t ∈ rho.events → 0 < t ∧ Wakes E v t
  wake_restart : ∀ v t, 0 < t → t ≤ rho.horizon → v ∉ rho.faultyAt t →
    Wakes E v t → Event.restart v t ∈ rho.events
  -- Selection.
  selValid : SelValid rho

/-- The run's communication log (L0 `CommLog`): engine releases, accepted arrivals
and inboxes, independently of handler admission. Network conditions are the L0 ones
(`CommLog.PSync`, `CommLog.SyncUntil`, …) on `rho.point` and `rho.log`. -/
def log : CommLog V (protoOf F E).Object :=
  ⟨rho.releases, rho.receives, rho.inbox, (protoOf F E).slow⟩

end Run

end Consensus.Model

end
