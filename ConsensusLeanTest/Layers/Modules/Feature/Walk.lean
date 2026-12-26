module
public import ConsensusLeanTest.Layers.Modules.Chain.Run
public import Mathlib.Order.Cover
public import Mathlib.Logic.Relation

@[expose] public section

/-! # The head by a walk

For the head, a validator that voted twice counts for every block. Then two blocks that are not on
one chain can both have a majority, so there may be no highest one. Instead a node walks up from its
highest lock, always to the child with the greatest score. For the result a validator that voted
twice still counts for no block. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B]

/-- Who voted for two blocks. -/
def doubles (votes : Votes V B) : Set V := {v | ∃ X Y, (v, X) ∈ votes ∧ (v, Y) ∈ votes ∧ X ≠ Y}

/-- **The score** of `C` for the head: who supports it, and who voted twice. -/
def score (size : Set V → Nat) (votes : Votes V B) (C : B) : Nat :=
  size (doubles votes ∪ support votes votes C)

/-- **A step** from `X` to its child `Y` (`X ⋖ Y`): `Y` has more than half of the validators heard
from, and a greater score than every other child. Between equal scores `rank` decides. -/
def Step (rank : B → Nat) (size : Set V → Nat) (votes : Votes V B) (X Y : B) : Prop :=
  X ⋖ Y ∧ size (heard votes) < 2 * score size votes Y ∧ ∀ Z, X ⋖ Z → Z ≠ Y →
    score size votes Z < score size votes Y ∨
      score size votes Z = score size votes Y ∧ rank Z < rank Y

variable [OrderBot B]

/-- **The head**: where the walk ends that starts at the highest lock, or at genesis if there is no
lock. -/
def Run.WalkHead (r : Run V B) (rank : B → Nat) (size : Nat → Set V → Nat) (v : V) (s : Nat)
    (votes : Votes V B) (H : B) : Prop :=
  ∃ X, (X = ⊥ ∨ r.Locked v (s + 1) X) ∧ (∀ Y, r.Locked v (s + 1) Y → Y ≤ X) ∧
    Relation.ReflTransGen (Step rank (size s) votes) X H ∧ ∀ Y, ¬ Step rank (size s) votes H Y

/-- The designs with the simple result, and this head. -/
def Design.walking (rank : B → Nat) (size : Nat → Set V → Nat) (locks : LockRule V B) :
    Design V B where
  size
  result r := r.Result size
  locks
  head r := r.WalkHead rank size

end Consensus.Layers.Modules
end
