module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.Chain.Weight

@[expose] public section

/-! # Still to be proved for weights -/

namespace Consensus.Layers.Steps.Weights

/-- Weights add up. -/
def WeightsCount : Prop := ∀ (V : Type) [Finite V] (w : Nat → V → Nat),
  Chain.Counts fun s => weight (w s)

end Consensus.Layers.Steps.Weights
end
