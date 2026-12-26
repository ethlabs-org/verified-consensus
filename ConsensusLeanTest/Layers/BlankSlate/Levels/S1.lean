module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Unit
public import ConsensusLeanTest.Layers.BlankSlate.Voting.GivingUp
public import ConsensusLeanTest.Layers.BlankSlate.Voting.OneProposer

@[expose] public section

/-! # S1. Goldilocks with fast locks, and giving up a lock

E1 with locks that their holder gives up when half of the committee votes against them. The claims
are those of E1: a node always has a head; safety and progress in runs that are good from the start;
and survival of an outage, if in every slot the others are fewer than half of the committee. -/

namespace Consensus.Slate.S1

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B] (committee : Nat → Set V)

/-- **The protocol.** -/
def yielding (k n : Nat) : Protocol V B := withGivingUp unit one committee k n

/-- **A node always has a head**, on block trees in which every block has finitely many
ancestors. -/
def HeadExists (k n : Nat) : Prop := ∀ r, (yielding V B committee k n).Follows r →
  (∀ X : B, {Y | Y ≤ X}.Finite) → ∀ v s votes, ∃ H, r.Head unit v s votes H

/-- **Safety** of runs that are good from the start. -/
def Safe (k n : Nat) : Prop := (yielding V B committee k n).SafeFromStart

/-- **Progress** in runs that are good from the start. -/
def Live (k n : Nat) : Prop := (yielding V B committee k n).LiveFromStart

/-- **The output survives an outage**, if the others are always fewer than half of the committee. -/
def Survives (k n : Nat) : Prop := (yielding V B committee k n).Survives

end Consensus.Slate.S1

end
