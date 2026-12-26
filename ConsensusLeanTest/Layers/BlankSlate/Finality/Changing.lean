module
public import ConsensusLeanTest.Layers.BlankSlate.Finality.Rules
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-! # Quorums: validator sets that change along the chain -/

namespace Consensus.Slate.Finality

variable {V B : Type}

/-- A validator set: what each validator weighs. -/
abbrev Stake (V : Type) := V → Nat

/-- The weight of some validators in a set. -/
noncomputable def mass (w : Stake V) (S : Set V) : Nat := ∑ᶠ v ∈ S, w v

/-- **Changing sets.** `sets b` are the validator sets that decide a vote on chain `b`: usually one,
and two while the set changes. Enough is two thirds of the weight of each of them. A third is a
third of the weight of one set that decides on one of the two chains. -/
noncomputable def changing (sets : B → List (Stake V)) : Quorums V B where
  enough b S := ∀ w ∈ sets b, 2 * mass w Set.univ ≤ 3 * mass w S
  third b b' S := ∃ w, (w ∈ sets b ∨ w ∈ sets b') ∧ mass w Set.univ ≤ 3 * mass w S

end Consensus.Slate.Finality

end
