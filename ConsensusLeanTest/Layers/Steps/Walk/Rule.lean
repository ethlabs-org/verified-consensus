module
public import ConsensusLeanTest.Layers.Steps.Chain.Run
public import Mathlib.Logic.Relation
public import Mathlib.Order.Cover

@[expose] public section

/-! # Finding the head by a walk

For the head, a validator that voted twice counts for every block. Two conflicting blocks can then
both have more than half, so there need not be a highest one. The node walks up its blocks instead,
from its highest lock, and always to the child that counts most. Results are found as before. -/

namespace Consensus.Layers.Steps.Walk

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- The validators that voted for two blocks. -/
def votedTwice (votes : Votes V B) : Set V := {v | ∃ X Y, (v, X) ∈ votes ∧ (v, Y) ∈ votes ∧ X ≠ Y}

/-- What counts for `C` as a head: its supporters, and all who voted twice. -/
def score (size : Nat → Set V → Nat) (s : Nat) (votes : Votes V B) (C : B) : Nat :=
  size s (votedTwice votes ∪ support votes votes C)

/-- The children of `H` to which the walk may go: `known` blocks for which more than half count. -/
def children (size : Nat → Set V → Nat) (known : Set B) (s : Nat) (votes : Votes V B) (H : B) :
    Set B := {D | D ∈ known ∧ H ⋖ D ∧ size s (heard votes) < 2 * score size s votes D}

/-- **A step of the walk**: to the child with the greatest score, and among equals to the one with
the lowest `rank`. -/
def Step (size : Nat → Set V → Nat) (known : Set B) (rank : B → Nat) (s : Nat) (votes : Votes V B)
    (H D : B) : Prop := D ∈ children size known s votes H ∧
  ∀ D' ∈ children size known s votes H, D' ≠ D → score size s votes D' < score size s votes D ∨
    score size s votes D' = score size s votes D ∧ rank D < rank D'

/-- **The head**: where the walk ends that starts at the highest lock, or at genesis if there is no
lock. -/
def IsEnd (size : Nat → Set V → Nat) (known : Set B) (rank : B → Nat) (locks : Set B) (s : Nat)
    (votes : Votes V B) (H : B) : Prop :=
  ∃ X, (X = ⊥ ∨ X ∈ locks) ∧ (∀ Y ∈ locks, Y ≤ X) ∧
    Relation.ReflTransGen (Step size known rank s votes) X H ∧
      ∀ D, ¬ Step size known rank s votes H D

/-- **Counting with a walk.** `known v s` are the blocks that node `v` has when it uses the votes of
slot `s`. -/
def byWalk (size : Nat → Set V → Nat) (known : V → Nat → Set B) (rank : B → Nat) : Count V B where
  size := size
  finds _ s early all := {C | Majority size s early all C}
  heads v s locks votes := {H | IsEnd size (known v s) rank locks s votes H}

/-- What is assumed of the blocks that a node has: they are finitely many, and with each vote that
the node counts, it has the block voted for and all blocks below that. -/
structure Knows (r : Run V B) (known : V → Nat → Set B) : Prop where
  finite : ∀ v s, (known v s).Finite
  voted : ∀ s, ∀ v ∈ r.awake s, ∀ x X, (x, X) ∈ r.seen v s 5 → ∀ C ≤ X, C ∈ known v s

end Consensus.Layers.Steps.Walk
end
