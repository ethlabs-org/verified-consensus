module
public import ConsensusLeanTest.Layers.Chain.LockRule

@[expose] public section

/-! # Two lock rules together -/

namespace Consensus.Layers.Chain

variable {V B : Type}

/-- A node has the locks of both rules. Each rule sees the locks of both. -/
def LockRule.and (ρ ρ' : LockRule V B) : LockRule V B := fun j n H => ρ j n H ∪ ρ' j n H

end Consensus.Layers.Chain
end
