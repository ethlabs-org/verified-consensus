module
public import ConsensusLean.Init

/-! # Slot-indexed committee dictionaries -/

@[expose] public section

namespace Consensus.Goldilocks.AC

/-- The validators selected for each slot, independently of an execution engine. -/
structure CommitteeDict (n : Nat) where
  committee : Nat → Set (Fin n)

end Consensus.Goldilocks.AC

end
