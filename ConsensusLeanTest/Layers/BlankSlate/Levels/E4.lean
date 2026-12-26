module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Unit
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Slow
public import ConsensusLeanTest.Layers.BlankSlate.Voting.TwoProposers

@[expose] public section

/-! # E4. Goldilocks with two proposers

G1 with another way to propose: a slot can have up to two honest proposers. The claims: safety and
survival as in G1, and progress in the slots with one proposer. -/

namespace Consensus.Slate.E4

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol.** -/
def twoPaper (k : Nat) : Protocol V B := withSlow unit two k

/-- **Safety**, with recovery after a bad start. -/
def Safe (k : Nat) : Prop := (twoPaper V B k).Safe

/-- **Progress** in the slots with one proposer. -/
def Live (k : Nat) : Prop := (twoPaper V B k).Live

/-- **The output survives an outage.** -/
def Survives (k : Nat) : Prop := (twoPaper V B k).Survives

end Consensus.Slate.E4

end
