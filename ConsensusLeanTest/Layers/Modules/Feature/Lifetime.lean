module
public import ConsensusLeanTest.Layers.Modules.Chain.Run

@[expose] public section

/-! # Another lock lifetime

The locks of a rule, but none binds votes for more than `l` slots. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B]

/-- The same locks, but up to slot `j + l` at most. -/
def LockRule.upTo (l : Nat) (ρ : LockRule V B) : LockRule V B := fun r v j s =>
  {X ∈ ρ r v j s | s ≤ j + l}

end Consensus.Layers.Modules
end
