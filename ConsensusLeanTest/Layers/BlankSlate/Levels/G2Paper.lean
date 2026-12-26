module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G2
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1

@[expose] public section

/-! # G2, for Goldilocks: the available chain at node level

The node level of `Levels/G2` with the choices of G1: one vote each, a slow lock, one proposer. The
claims are those of G1, about the run that `Exec.run` reads off the node states. -/

namespace Consensus.Slate.G2

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- An execution of Goldilocks at node level. -/
def Follows (k : Nat) (e : Exec V B) : Prop := e.Valid k unit one k

/-- **Safety**, with recovery after a bad start. -/
def Safe (k : Nat) : Prop :=
  ∀ e : Exec V B, Follows V B k e → ((G1.paper V B k).sys (e.run k)).Safe (k + k)

/-- **Progress.** -/
def Live (k : Nat) : Prop :=
  ∀ e : Exec V B, Follows V B k e → ((G1.paper V B k).sys (e.run k)).Live (k + k)

/-- **The output survives an outage.** -/
def Survives (k : Nat) : Prop :=
  ∀ e : Exec V B, Follows V B k e → ((G1.paper V B k).sys (e.run k)).Survives k k

end Consensus.Slate.G2

end
