module
public import ConsensusLeanTest.Layers.Chain.Votes
public import Mathlib.Data.Set.Image

@[expose] public section

/-! # Locks, and the rules that write them

A lock is a block that binds a node's vote. A rule says which locks a node writes after a slot. -/

namespace Consensus.Layers.Chain

variable {V B : Type}

/-- A lock. -/
structure Lock (B : Type) where
  /-- The name of the rule that wrote it. -/
  kind : String
  block : B
  /-- The last slot in which it binds votes. -/
  last : Nat

/-- What a node wrote down about each slot up to `j`. -/
abbrev Past (V B : Type) (j : Nat) := (i : Nat) → i ≤ j → Note V B

/-- The node's results in the `k` slots up to `j` all extend `X`. -/
def Past.Rests [PartialOrder B] {j : Nat} (n : Past V B j) (k : Nat) (X : B) : Prop :=
  k ≤ j + 1 ∧ ∀ i, ∀ h : i ≤ j, j < i + k → ∃ R, (n i h).result = some R ∧ X ≤ R

/-- **A lock rule**: the locks that a node writes after slot `j`, given what it wrote down up to
then, and the locks that it holds. -/
abbrev LockRule (V B : Type) := (j : Nat) → Past V B j → (held : Set (Lock B)) → Set (Lock B)

end Consensus.Layers.Chain
end
