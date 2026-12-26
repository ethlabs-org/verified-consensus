module
public import ConsensusLeanTest.Layers.Steps.Finality.Obligations
public import ConsensusLeanTest.Layers.Steps.ValidatorSet.Level

@[expose] public section

/-! # Still to be proved for a changing validator set -/

namespace Consensus.Layers.Steps.ValidatorSet

/-- Whatever contains the common part of two sets of two thirds of the weight has a third of it. -/
def WeightsMeet : Prop := ∀ (V : Type) [Finite V] (w : V → Nat) (S S' A : Set V),
  2 * weight w Set.univ ≤ 3 * weight w S → 2 * weight w Set.univ ≤ 3 * weight w S' → S ∩ S' ⊆ A →
    weight w Set.univ ≤ 3 * weight w A

end Consensus.Layers.Steps.ValidatorSet
end
