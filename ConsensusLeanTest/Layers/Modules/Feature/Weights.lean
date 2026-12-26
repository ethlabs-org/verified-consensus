module
public import ConsensusLeanTest.Layers.Modules.Chain.Run
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-! # Weights

In each slot every validator has a weight, the same at all nodes. A set of validators counts as much
as the weights of its members together. -/

namespace Consensus.Layers.Modules

/-- The weight of a set of validators in slot `s`. -/
noncomputable def weigh {V : Type} (weight : Nat → V → Nat) (s : Nat) (A : Set V) : Nat :=
  ∑ᶠ v ∈ A, weight s v

end Consensus.Layers.Modules
end
