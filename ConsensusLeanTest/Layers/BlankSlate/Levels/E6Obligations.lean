module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E6
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Glue

@[expose] public section

/-! # E6: what is left to prove

Two obligations of its own, both about the fast lock next to the slow lock that binds for `l`
slots: this pair of kinds is new. From E1 it takes `HeadOfChain`, from E2 `Counted`, from E4
`Followed`, as they are. -/

namespace Consensus.Slate.E6

open Consensus.Slate.Voting Consensus.Slate.Carry

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- The two kinds of lock of a node are on one chain. -/
def OnOneChain (k l n : Nat) : Prop := ∀ (c : Counting V B) p committee r, n ≤ l → l ≤ k →
  (withBoth V B committee c p k l n).Follows r →
    ∀ v s X Y, r.locked v s X → r.locked v s Y → OneChain X Y

/-- A lock of either kind is written only on what was voted for, also in an outage. -/
def Written (k l n : Nat) : Prop := ∀ (c : Counting V B) p committee, CountLaws c →
  ProposeLaws p → n ≤ l → l ≤ k → (withBoth V B committee c p k l n).Written

end Consensus.Slate.E6

end
