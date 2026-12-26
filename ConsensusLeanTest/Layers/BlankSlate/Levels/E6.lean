module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Weighted
public import ConsensusLeanTest.Layers.BlankSlate.Voting.SlowFor
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Fast
public import ConsensusLeanTest.Layers.BlankSlate.Voting.TwoProposers

@[expose] public section

/-! # E6. All four together

Fast locks, weights, the lifetime `l` and two proposers in one protocol. The claims are those of
the parts together: a node always has a head; safety and progress in runs that are good from the
start, progress in the slots with one proposer; and survival of an outage that ends by slot `m + l`,
if the others always weigh less than half of the committee. -/

namespace Consensus.Slate.E6

open Consensus.Slate.Voting

variable (V B : Type) [PartialOrder B] [OrderBot B] (w : Nat → V → Nat) (committee : Nat → Set V)

/-- The protocol with a slow lock that binds for `l` slots and a fast lock that binds for `n`, for a
way to count and a way to propose. -/
def withBoth (c : Counting V B) (p : Proposing V B) (k l n : Nat) : Protocol V B where
  counting := c
  kinds := [slowFor k l, fast c committee n]
  proposing := p
  span := k
  life := l
  hold := l
  calm r := ∀ s, r.voters s ∪ r.others s ⊆ committee s ∧
    c.Outnumber s (committee s \ r.others s) (r.others s)

/-- **The protocol**, with `2 ≤ n ≤ l ≤ k`. -/
noncomputable def full (k l n : Nat) : Protocol V B :=
  withBoth V B committee (weighted w) two k l n

/-- **A node always has a head**, on block trees in which every block has finitely many
ancestors. -/
def HeadExists (k l n : Nat) : Prop := ∀ r, (full V B w committee k l n).Follows r →
  (∀ X : B, {Y | Y ≤ X}.Finite) → ∀ v s votes, ∃ H, r.Head (weighted w) v s votes H

/-- **Safety** of runs that are good from the start. -/
def Safe (k l n : Nat) : Prop := (full V B w committee k l n).SafeFromStart

/-- **Progress** in runs that are good from the start, in the slots with one proposer. -/
def Live (k l n : Nat) : Prop := (full V B w committee k l n).LiveFromStart

/-- **The output survives an outage.** -/
def Survives (k l n : Nat) : Prop := (full V B w committee k l n).Survives

end Consensus.Slate.E6

end
