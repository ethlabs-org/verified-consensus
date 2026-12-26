module
public import ConsensusLeanTest.Layers.Chain.LockRule

@[expose] public section

/-! # Slow locks -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B]

/-- **Slow locks.** If its results in the `k` slots up to `j` extended `X`, a node writes a lock on
`X`. The result of `j` is known only in the middle of slot `j + 1`, so the lock binds votes in slots
`j + 2` to `j + k`. Locks need `k ≥ 2`. -/
def slowLocks (k : Nat) : LockRule V B := fun j n _ =>
  {L | L.kind = "slow" ∧ n.Rests k L.block ∧ L.last = j + k}

end Consensus.Layers.Chain
end
