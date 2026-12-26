module
public import ConsensusLeanTest.Layers.Chain.Held
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-! # Fast locks

A fast lock is written after a single slot, if at least half of the slot's committee supports the
block. -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B]

/-- The blocks below the node's result of slot `j` that at least half of the committee supports. -/
def HalfSupport (size : Nat → Set V → Nat) (committee : Nat → Set V) (j : Nat) (n : Note V B) :
    Set B :=
  {X | (∃ R, n.result = some R ∧ X ≤ R) ∧
    size j (committee j) ≤ 2 * size j (support n.early n.all X)}

/-- **Fast locks.** After slot `j` the node takes the highest block with half support. It writes a
lock on it, unless the block conflicts with a lock that it holds, of any rule. `last j H` is the
last slot in which the lock binds votes, and may depend on the locks `H` that the node holds. -/
def fastLocks (size : Nat → Set V → Nat) (committee : Nat → Set V)
    (last : Nat → Set (Lock B) → Nat) : LockRule V B := fun j n H =>
  {L | L.kind = "fast" ∧ IsGreatest (HalfSupport size committee j (n j le_rfl)) L.block ∧
    (∀ M ∈ H, OneChain L.block M.block) ∧ L.last = last j H}

end Consensus.Layers.Chain
end
