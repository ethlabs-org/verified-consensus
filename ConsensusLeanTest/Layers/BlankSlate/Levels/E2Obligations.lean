module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E2
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Laws

@[expose] public section

/-! # E2: what is left to prove

One obligation of its own. From G1 it takes `Lasting`, `Written` and `Followed` as they are. -/

namespace Consensus.Slate.E2

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B] (w : Nat → V → Nat)

/-- Counting by weight meets the laws of counting. -/
def Counted : Prop := CountLaws (weighted w : Counting V B)

end Consensus.Slate.E2

end
