module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Heard

@[expose] public section

/-! # Counting: one validator, one vote -/

namespace Consensus.Slate.Voting

variable {V B : Type} [LE B]

/-- **One vote each.** A block has a majority if more than half of the validators heard from
support it. A set outnumbers another if it has more members. -/
def unit : Counting V B where
  Majority _ early all C := (heard all).ncard < 2 * (support early all C).ncard
  Outnumber _ A O := O.ncard < A.ncard

end Consensus.Slate.Voting

end
