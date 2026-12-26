module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Weighted
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Slow
public import ConsensusLeanTest.Layers.BlankSlate.Voting.OneProposer

@[expose] public section

/-! # E2. Goldilocks with weights

G1 with another way to count: every validator has a weight in each slot, and all counts are by
weight. The claims are those of G1. -/

namespace Consensus.Slate.E2

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B] (w : Nat → V → Nat)

/-- **The protocol.** -/
noncomputable def weightedPaper (k : Nat) : Protocol V B := withSlow (weighted w) one k

/-- **Safety**, with recovery after a bad start. -/
def Safe (k : Nat) : Prop := (weightedPaper V B w k).Safe

/-- **Progress.** -/
def Live (k : Nat) : Prop := (weightedPaper V B w k).Live

/-- **The output survives an outage.** -/
def Survives (k : Nat) : Prop := (weightedPaper V B w k).Survives

end Consensus.Slate.E2

end
