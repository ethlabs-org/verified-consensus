module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Rules

@[expose] public section

/-! # Who is heard and who supports a block -/

namespace Consensus.Slate.Voting

variable {V B : Type}

/-- The validators heard from. -/
def heard (all : Votes V B) : Set V := {v | ∃ X, (v, X) ∈ all}

/-- The validators that support `C`: heard voting once only, in time, for an extension of `C`. -/
def support [LE B] (early all : Votes V B) (C : B) : Set V :=
  {v | (∃ X, (v, X) ∈ early ∧ C ≤ X) ∧ ∀ X Y, (v, X) ∈ all → (v, Y) ∈ all → X = Y}

end Consensus.Slate.Voting

end
