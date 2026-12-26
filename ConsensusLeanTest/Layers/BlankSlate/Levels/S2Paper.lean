module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.S2
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1

@[expose] public section

/-! # S2, for Goldilocks: the available chain with nodes that restart

The level of `Levels/S2` with the choices of G1. The claims of G1 carry over: they are those of G1,
about the run of an execution. -/

namespace Consensus.Slate.S2

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- An execution of Goldilocks with nodes that remember, sleep and restart. -/
def Follows (k : Nat) (e : Exec V B) : Prop := e.Valid unit one k k

/-- **Safety**, with recovery after a bad start. -/
def Safe (k : Nat) : Prop :=
  ∀ e : Exec V B, Follows V B k e → ((G1.paper V B k).sys e.run).Safe (k + k)

/-- **Progress.** -/
def Live (k : Nat) : Prop :=
  ∀ e : Exec V B, Follows V B k e → ((G1.paper V B k).sys e.run).Live (k + k)

/-- **The output survives an outage.** -/
def Survives (k : Nat) : Prop :=
  ∀ e : Exec V B, Follows V B k e → ((G1.paper V B k).sys e.run).Survives k k

end Consensus.Slate.S2

end
