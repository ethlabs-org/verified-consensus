module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Weighted
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Fast
public import ConsensusLeanTest.Layers.BlankSlate.Voting.OneProposer

@[expose] public section

/-! # E5. Fast locks and weights together

Made from E1 and E2: the protocol with slow and fast locks, counted by weight. "Half of the
committee" is then by weight, because the fast lock counts as its protocol counts. The claims are
those of E1. -/

namespace Consensus.Slate.E5

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B] (w : Nat → V → Nat) (committee : Nat → Set V)

/-- **The protocol.** -/
noncomputable def fastWeighted (k n : Nat) : Protocol V B :=
  withFast (weighted w) one committee k n

/-- **A node always has a head**, on block trees in which every block has finitely many
ancestors. -/
def HeadExists (k n : Nat) : Prop := ∀ r, (fastWeighted V B w committee k n).Follows r →
  (∀ X : B, {Y | Y ≤ X}.Finite) → ∀ v s votes, ∃ H, r.Head (weighted w) v s votes H

/-- **Safety** of runs that are good from the start. -/
def Safe (k n : Nat) : Prop := (fastWeighted V B w committee k n).SafeFromStart

/-- **Progress** in runs that are good from the start. -/
def Live (k n : Nat) : Prop := (fastWeighted V B w committee k n).LiveFromStart

/-- **The output survives an outage**, if the others always weigh less than half of the
committee. -/
def Survives (k n : Nat) : Prop := (fastWeighted V B w committee k n).Survives

end Consensus.Slate.E5

end
