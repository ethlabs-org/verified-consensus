module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Unit
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Fast
public import ConsensusLeanTest.Layers.BlankSlate.Voting.OneProposer

@[expose] public section

/-! # E1. Goldilocks with fast locks

G1 with a second kind of lock. The claims: a node always has a head; safety and progress in runs
that are good from the start; and survival of an outage, if in every slot the others are fewer than
half of the committee. Recovery after a bad start is not claimed: a fast lock rests on one result,
and so does not last as a slow lock does. -/

namespace Consensus.Slate.E1

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B] (committee : Nat → Set V)

/-- **The protocol.** A fast lock binds for the slots `j + 2` to `j + n`, with `2 ≤ n ≤ k`. -/
def fastPaper (k n : Nat) : Protocol V B := withFast unit one committee k n

/-- **A node always has a head**, on block trees in which every block has finitely many
ancestors. -/
def HeadExists (k n : Nat) : Prop := ∀ r, (fastPaper V B committee k n).Follows r →
  (∀ X : B, {Y | Y ≤ X}.Finite) → ∀ v s votes, ∃ H, r.Head unit v s votes H

/-- **Safety** of runs that are good from the start. -/
def Safe (k n : Nat) : Prop := (fastPaper V B committee k n).SafeFromStart

/-- **Progress** in runs that are good from the start. -/
def Live (k n : Nat) : Prop := (fastPaper V B committee k n).LiveFromStart

/-- **The output survives an outage**, if the others are always fewer than half of the committee. -/
def Survives (k n : Nat) : Prop := (fastPaper V B committee k n).Survives

end Consensus.Slate.E1

end
