module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E1
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Glue

@[expose] public section

/-! # E1: what is left to prove

Three obligations of its own, each for every way to count and to propose that meets its laws. From
G1 it takes `Counted` and `Followed` as they are, and needs neither `Lasting` nor G1's `Written`. -/

namespace Consensus.Slate.E1

open Consensus.Slate.Voting Consensus.Slate.Carry

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **Slow and fast locks of a node are on one chain** (how the two kinds work together). -/
def OnOneChain (k n : Nat) : Prop := ∀ (c : Counting V B) p committee r, n ≤ k →
  (withFast c p committee k n).Follows r → ∀ v s X Y, r.locked v s X → r.locked v s Y → OneChain X Y

/-- **A node whose locks are on one chain has a head**, on block trees in which every block has
finitely many ancestors. About counting only; it does not know the kinds of lock. -/
def HeadOfChain : Prop := ∀ (c : Counting V B) (r : Run V B), CountLaws c →
  (∀ a b d : B, a ≤ d → b ≤ d → OneChain a b) → (∀ X : B, {Y | Y ≤ X}.Finite) → ∀ v s,
    (∀ X Y, r.locked v (s + 1) X → r.locked v (s + 1) Y → OneChain X Y) →
      ∀ votes, ∃ H, r.Head c v s votes H

/-- **A lock of either kind is written only on what was voted for**, also in an outage, if the
others are always fewer than half of the committee. -/
def Written (k n : Nat) : Prop := ∀ (c : Counting V B) p committee, CountLaws c → ProposeLaws p →
  n ≤ k → (withFast c p committee k n).Written

end Consensus.Slate.E1

end
