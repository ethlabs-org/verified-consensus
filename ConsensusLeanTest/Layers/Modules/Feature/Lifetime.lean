module
public import ConsensusLeanTest.Layers.Modules.Chain.Run

@[expose] public section

/-! # Another lock lifetime

The locks of a rule, but none binds votes for more than `l` slots. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B]

/-- The same locks, bound up to slot `j + l` at most. -/
def LockRule.upTo (l : Nat) (ρ : LockRule V B) : LockRule V B := fun r v j =>
  {L | ∃ M ∈ ρ r v j, L.block = M.block ∧ L.last = min M.last (j + l)}

end Consensus.Layers.Modules
end
