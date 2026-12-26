module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E7
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Laws

@[expose] public section

/-! # E7: what is left to prove

One obligation of its own. `S2.Linked` is stated for every lock kind and every such counting. -/

namespace Consensus.Slate.E7

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B] (w : Nat → V → Nat)

/-- Counting by weight, a majority for a block is one for the blocks below it. -/
def Down : Prop := (weighted w : Counting V B).Downward

end Consensus.Slate.E7

end
