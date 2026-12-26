module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Heard
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-! # Counting: by weight -/

namespace Consensus.Slate.Voting

variable {V B : Type} [LE B]

/-- The weight of a set of validators in a slot. -/
noncomputable def weight (w : Nat → V → Nat) (s : Nat) (S : Set V) : Nat := ∑ᶠ v ∈ S, w s v

/-- **By weight.** In each slot every validator has a weight, the same at all nodes. A block has a
majority if those that support it weigh more than half of those heard from. A set outnumbers
another if it weighs more. -/
noncomputable def weighted (w : Nat → V → Nat) : Counting V B where
  Majority s early all C := weight w s (heard all) < 2 * weight w s (support early all C)
  Outnumber s A O := weight w s O < weight w s A

end Consensus.Slate.Voting

end
