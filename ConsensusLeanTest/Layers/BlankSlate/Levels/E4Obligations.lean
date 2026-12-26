module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E4
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Glue

@[expose] public section

/-! # E4: what is left to prove

One obligation of its own, for every way to count and every list of locks. From G1 it takes
`Counted`, `Lasting` and `Written` as they are. -/

namespace Consensus.Slate.E4

open Consensus.Slate.Voting Consensus.Slate.Carry

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- With up to two proposers, the one honest proposer of a slot is followed. -/
def Followed : Prop :=
  ∀ (c : Counting V B) kinds (r : Run V B), CountLaws c → r.Follows c kinds two →
    LeadLaws (r.sys c kinds two)

end Consensus.Slate.E4

end
