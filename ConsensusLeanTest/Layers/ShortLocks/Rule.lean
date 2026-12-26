module
public import ConsensusLeanTest.Layers.Chain.LockRule

@[expose] public section

/-! # A lock lifetime of its own -/

namespace Consensus.Layers.Chain

variable {V B : Type}

/-- **A shorter life**, for the locks of any rule: the same locks, but none binds for more than `l`
slots. -/
def LockRule.upTo (l : Nat) (ρ : LockRule V B) : LockRule V B := fun j n H =>
  (fun L => { L with last := min L.last (j + l) }) '' ρ j n H

end Consensus.Layers.Chain
end
