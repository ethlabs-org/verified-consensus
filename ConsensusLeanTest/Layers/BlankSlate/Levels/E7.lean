module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G2
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Weighted
public import ConsensusLeanTest.Layers.BlankSlate.Voting.SlowFor
public import ConsensusLeanTest.Layers.BlankSlate.Voting.OneProposer

@[expose] public section

/-! # E7. The node level with weights and the lifetime `l`

Weights and the lifetime carried down to the node level: the text of `Levels/G2` with counting by
weight and a lock that binds for `l` slots. The claims are those of the paper level with these two
choices, about the run that `Exec.run` reads off the node states. -/

namespace Consensus.Slate.E7

open Consensus.Slate.Voting Consensus.Slate.G2

variable (V B : Type) [PartialOrder B] [OrderBot B] (w : Nat → V → Nat)

/-- An execution at node level. -/
def Follows (k l : Nat) (e : Exec V B) : Prop := e.Valid l (weighted w) one k

/-- The paper level that it refines. -/
noncomputable def above (k l : Nat) : Protocol V B := withSlowFor (weighted w) one k l

/-- **Safety**, with recovery after a bad start. -/
def Safe (k l : Nat) : Prop :=
  ∀ e : Exec V B, Follows V B w k l e → ((above V B w k l).sys (e.run l)).Safe (k + l)

/-- **Progress.** -/
def Live (k l : Nat) : Prop :=
  ∀ e : Exec V B, Follows V B w k l e → ((above V B w k l).sys (e.run l)).Live (k + l)

/-- **The output survives an outage.** -/
def Survives (k l : Nat) : Prop :=
  ∀ e : Exec V B, Follows V B w k l e → ((above V B w k l).sys (e.run l)).Survives k l

end Consensus.Slate.E7

end
