module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E3
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Glue

@[expose] public section

/-! # E3: what is left to prove

Two obligations of its own, for every way to count and to propose that meets its laws. From G1 it
takes `Counted` and `Followed` as they are. -/

namespace Consensus.Slate.E3

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- A lock written after `k` good slots is voted for by all ever after, if `l ≤ k`. -/
def Lasting (k l : Nat) : Prop := ∀ (c : Counting V B) p, CountLaws c → ProposeLaws p → l ≤ k →
  (withSlowFor c p k l).Lasting

/-- A lock is written only on what was voted for, also in an outage that ends by slot `m + l`. -/
def Written (k l : Nat) : Prop := ∀ (c : Counting V B) p, CountLaws c → ProposeLaws p → l ≤ k →
  (withSlowFor c p k l).Written

end Consensus.Slate.E3

end
