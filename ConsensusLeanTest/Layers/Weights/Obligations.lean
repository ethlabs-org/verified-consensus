module
public import ConsensusLeanTest.Layers.Chain.Contracts
public import ConsensusLeanTest.Layers.Chain.Weight

@[expose] public section

/-! # Still to be proved for weights -/

namespace Consensus.Layers.Weights

/-- Weights add up. -/
def WeightsCount : Prop := ∀ (V : Type) [Finite V] (w : Nat → V → Nat),
  Chain.Counts fun s => weight (w s)

end Consensus.Layers.Weights
end
