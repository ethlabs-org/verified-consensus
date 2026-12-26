module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.S1
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Glue

@[expose] public section

/-! # S1: what is left to prove

Three obligations of its own, each for every way to count and to propose that meets its laws. From
E1 it takes `HeadOfChain`, from G1 `Counted` and `Followed`, as they are. -/

namespace Consensus.Slate.S1

open Consensus.Slate.Voting Consensus.Slate.Carry

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- The locks of a node are on one chain, with giving up. -/
def OnOneChain (k n : Nat) : Prop := ∀ (c : Counting V B) p committee r, n ≤ k →
  (withGivingUp c p committee k n).Follows r →
    ∀ v s X Y, r.locked v s X → r.locked v s Y → OneChain X Y

/-- A lock of either kind is written only on what was voted for, also in an outage. -/
def Written (k n : Nat) : Prop := ∀ (c : Counting V B) p committee, CountLaws c → ProposeLaws p →
  n ≤ k → (withGivingUp c p committee k n).Written

/-- **A slow lock is not given up while all voters vote for its block**, if the others are always
fewer than half of the committee: then fewer than half oppose the block. -/
def Stays (k n : Nat) : Prop := ∀ (c : Counting V B) p committee, CountLaws c → ProposeLaws p →
  (withGivingUp c p committee k n).Stays (givingUp c committee p (slow k))

end Consensus.Slate.S1

end
