module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G2Paper
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Slow

@[expose] public section

/-! # G2: what is left to prove

One obligation of its own, the link. The rest are the obligations of G1, unchanged. -/

namespace Consensus.Slate.G2

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The link**: what the nodes do is what the paper level says, for a lock that rests on `span`
results and binds for `life` slots, of kind `K`, with any counting and proposing. -/
def Linked (K : LockKind V B) (span life : Nat) : Prop :=
  ∀ (c : Counting V B) (p : Proposing V B), Refines c K p span life

end Consensus.Slate.G2

end
