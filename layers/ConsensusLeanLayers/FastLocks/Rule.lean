module
public import ConsensusLeanLayers.Chain.LockRule
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-! # Fast locks

A fast lock is written after a single slot, if at least half of the slot's committee supports the
block. -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B]

/-- **The others are fewer than half of the committee** in every slot from `g` on. Fast locks and
giving up locks need it, also during an outage. -/
def FewOthers (size : Nat → Set V → Nat) (committee others : Nat → Set V) (g : Nat := 0) : Prop :=
  ∀ s ≥ g, 2 * size s (others s) < size s (committee s)

/-- The blocks below the node's result of slot `j` that at least half of the committee supports. -/
def HalfSupport (size : Nat → Set V → Nat) (committee : Nat → Set V) (j : Nat) (n : Note V B) :
    Set B :=
  {X | (∃ R, n.result = some R ∧ X ≤ R) ∧
    size j (committee j) ≤ 2 * size j (support n.early n.all X)}

/-- **Fast locks.** After slot `j` the node writes a lock on the highest block with half support
that conflicts with no lock that it holds, of any rule. A lock on genesis would bind nothing, so it
writes none there. `last j H` is the last slot in which the lock binds votes, and may depend on the
locks `H` that the node holds. -/
def fastLocks [OrderBot B] (size : Nat → Set V → Nat) (committee : Nat → Set V)
    (last : Nat → Set (Lock B) → Nat) : LockRule V B := fun j n H =>
  {L | L.kind = "fast" ∧ L.block ≠ ⊥ ∧ L.last = last j H ∧
    IsGreatest {X ∈ HalfSupport size committee j (n j le_rfl) | ∀ M ∈ H, OneChain X M.block}
      L.block}

end Consensus.Layers.Chain
end
