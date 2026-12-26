module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.S2
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Unit
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Laws

@[expose] public section

/-! # S2: what is left to prove

Two obligations of its own. The rest are the obligations of G1, unchanged. -/

namespace Consensus.Slate.S2

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The link**: what the memories do is what the paper level says, for a lock that rests on
`span` results and binds for `life` slots, of kind `K`, with any proposing and any counting in which
a majority for a block is one for the blocks below it. -/
def Linked (K : LockKind V B) (span life : Nat) : Prop :=
  ∀ (c : Counting V B) (p : Proposing V B), c.Downward → Refines c K p span life

/-- Counting one vote each, a majority for a block is one for the blocks below it. -/
def Down : Prop := (unit : Counting V B).Downward

end Consensus.Slate.S2

end
