module
public import ConsensusLeanTest.Layers.Chain.Run
public import Mathlib.Logic.Relation
public import Mathlib.Order.Cover
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-! # Finding the head by a walk

A node walks up the tree, always to the child that counts most. All ways to find a head are walks:
they differ in where the walk starts, which blocks it may cross and where it may stop, and what
counts for a block. -/

namespace Consensus.Layers.Walk

open Chain

variable {V B : Type} [PartialOrder B]

/-- What a walk goes by. -/
structure Guide (B : Type) where
  /-- The blocks that the walk may cross. -/
  cross : Set B
  /-- The blocks where it may stop. -/
  stop : Set B
  /-- The blocks for which enough votes count. -/
  counts : B → Prop
  score : B → Nat
  /-- Among children with the same score, the one with the lowest rank is best. -/
  rank : B → Nat

namespace Guide

variable (g : Guide B)

/-- **The children of `H` that the walk may enter**: those that it may cross and for which enough
votes count. From a block where it may not stop, it enters children without enough votes too. -/
def children (H : B) : Set B := {D | H ⋖ D ∧ D ∈ g.cross ∧ (H ∈ g.stop → g.counts D)}

/-- **A step**: to the best of these children. -/
def Step (H D : B) : Prop := D ∈ g.children H ∧ ∀ D' ∈ g.children H, D' ≠ D →
  g.score D' < g.score D ∨ g.score D' = g.score D ∧ g.rank D < g.rank D'

/-- **The end** of the walk from the highest block of `start`. No child is left to enter. -/
def IsEnd (start : Set B) (H : B) : Prop :=
  ∃ X, IsGreatest start X ∧ Relation.ReflTransGen g.Step X H ∧ g.children H = ∅

end Guide

/-- The validators that voted for two blocks. -/
def votedTwice (votes : Votes V B) : Set V := {v | ∃ X Y, (v, X) ∈ votes ∧ (v, Y) ∈ votes ∧ X ≠ Y}

/-- What counts for `C` as a head: its supporters, and all who voted twice. So two conflicting
blocks can both have more than half. -/
def score (size : Nat → Set V → Nat) (s : Nat) (votes : Votes V B) (C : B) : Nat :=
  size s (votedTwice votes ∪ support votes votes C)

/-- **Today's walk** for given votes of slot `s`: enough is more than half of those heard from. -/
def byScore (size : Nat → Set V → Nat) (rank : B → Nat) (cross stop : Set B) (s : Nat)
    (votes : Votes V B) : Guide B :=
  ⟨cross, stop, fun D => size s (heard votes) < 2 * score size s votes D, score size s votes, rank⟩

/-- **The walk of the simple head**: who voted twice counts for no block, and the walk may cross all
blocks and stop anywhere. -/
def bySupport (size : Nat → Set V → Nat) (rank : B → Nat) (s : Nat) (votes : Votes V B) : Guide B :=
  ⟨Set.univ, Set.univ, Majority size s votes votes, fun C => size s (support votes votes C), rank⟩

variable [OrderBot B]

/-- **Counting with a walk.** `known v s` are the blocks that node `v` has when it votes in slot
`s`. It walks among them from its highest lock, or from genesis, and may stop anywhere. Results are
found as in the simple rule. -/
def byWalk (size : Nat → Set V → Nat) (rank : B → Nat) (known : V → Nat → Set B) : Count V B where
  size := size
  finds _ s early all := {C | Majority size s early all C}
  heads v s locks votes :=
    {H | (byScore size rank (known v (s + 1)) Set.univ s votes).IsEnd (insert ⊥ locks) H}

/-- What is assumed of the blocks that a node has: they are finitely many, and with each vote that
the node counts, it has the block voted for and all blocks below that. -/
structure Knows (r : Run V B) (known : V → Nat → Set B) : Prop where
  finite : ∀ v s, (known v s).Finite
  below : ∀ v s, ∀ b ∈ known v s, ∀ a ≤ b, a ∈ known v s
  voted : ∀ v s x X, (x, X) ∈ r.seen v s 5 → X ∈ known v (s + 1)

end Consensus.Layers.Walk
end
