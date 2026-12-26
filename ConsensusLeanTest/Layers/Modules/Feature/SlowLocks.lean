module
public import ConsensusLeanTest.Layers.Modules.Chain.Run

@[expose] public section

/-! # Slow locks

After `k` slots in a row whose results extend a block, a node locks on it for `k` slots. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B]

/-- **Slow locks.** The lock after slot `j` binds votes in slots `j + 2` to `j + k`. Locks need
`k ≥ 2`. -/
def slow (k : Nat) : LockRule V B := fun r v j => {L | r.Rests k v j L.block ∧ L.last = j + k}

end Consensus.Layers.Modules
end
