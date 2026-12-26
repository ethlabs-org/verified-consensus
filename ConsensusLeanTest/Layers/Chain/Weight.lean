module
public import ConsensusLean.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-! # Weight -/

namespace Consensus.Layers

open Classical in
/-- What the validators `A` weigh together. (Every set of validators is finite.) -/
noncomputable def weight {V : Type} (w : V → Nat) (A : Set V) : Nat :=
  if h : A.Finite then ∑ v ∈ h.toFinset, w v else 0

end Consensus.Layers
end
