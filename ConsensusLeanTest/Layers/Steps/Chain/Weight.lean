module
public import ConsensusLean.Init
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-! # Weight -/

namespace Consensus.Layers.Steps

/-- What the validators `A` weigh together. -/
noncomputable def weight {V : Type} (w : V → Nat) (A : Set V) : Nat := ∑ᶠ v ∈ A, w v

end Consensus.Layers.Steps
end
