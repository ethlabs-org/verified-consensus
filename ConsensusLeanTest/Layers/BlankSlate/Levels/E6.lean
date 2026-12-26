module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Weighted
public import ConsensusLeanTest.Layers.BlankSlate.Voting.SlowFor
public import ConsensusLeanTest.Layers.BlankSlate.Voting.TwoProposers

@[expose] public section

/-! # E6. Weights, the lifetime `l` and two proposers together

The protocol of all four extensions, with fast locks taken out again. The claims are those of the
three parts together, and recovery after a bad start is back: safety, progress in the slots with
one proposer, and survival of an outage that ends by slot `m + l`. -/

namespace Consensus.Slate.E6

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B] (w : Nat → V → Nat)

/-- **The protocol**, with `2 ≤ l ≤ k`. -/
noncomputable def full (k l : Nat) : Protocol V B := withSlowFor (weighted w) two k l

/-- **Safety**, with recovery after a bad start. -/
def Safe (k l : Nat) : Prop := (full V B w k l).Safe

/-- **Progress** in the slots with one proposer. -/
def Live (k l : Nat) : Prop := (full V B w k l).Live

/-- **The output survives an outage.** -/
def Survives (k l : Nat) : Prop := (full V B w k l).Survives

end Consensus.Slate.E6

end
