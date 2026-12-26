module
public import ConsensusLeanTest.Layers.Steps.Chain.Votes
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-! # Fast locks

A fast lock is written after a single slot, if at least half of the slot's committee supports the
block. Fast locks are added to the locks of any other rule, `base`. -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type} [PartialOrder B]

/-- The blocks below the node's result of slot `j` that at least half of the committee supports. -/
def HalfSupport (size : Nat → Set V → Nat) (committee : Nat → Set V) (n : Nat → Note V B)
    (j : Nat) : Set B :=
  {X | (∃ R, (n j).result = some R ∧ X ≤ R) ∧
    size j (committee j) ≤ 2 * size j (support (n j).early (n j).all X)}

/-- **The fast locks** that bind a vote in slot `s`. After slot `j` the node takes the highest block
with half support. It writes a lock on it, unless the block conflicts with a lock, of `base` or
fast, that the node still holds in slot `j + 1`. The lock binds votes in slots `j + 2` to `j + c`.
-/
def fastOnly (size : Nat → Set V → Nat) (committee : Nat → Set V) (c : Nat)
    (base : (Nat → Note V B) → Nat → Set B) (n : Nat → Note V B) (s : Nat) : Set B :=
  {X | ∃ j, ∃ _ : j + 2 ≤ s, s ≤ j + c ∧ IsGreatest (HalfSupport size committee n j) X ∧
    (∀ Y ∈ base n (j + 1), OneChain X Y) ∧
    ∀ Y ∈ fastOnly size committee c base n (j + 1), OneChain X Y}
termination_by s

/-- The locks of `base`, and fast locks. -/
def withFast (size : Nat → Set V → Nat) (committee : Nat → Set V) (c : Nat)
    (base : (Nat → Note V B) → Nat → Set B) (n : Nat → Note V B) (s : Nat) : Set B :=
  base n s ∪ fastOnly size committee c base n s

end Consensus.Layers.Steps.Chain
end
