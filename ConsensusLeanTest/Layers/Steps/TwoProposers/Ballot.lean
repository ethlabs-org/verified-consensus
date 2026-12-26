module
public import ConsensusLeanTest.Layers.Steps.Chain.Votes

@[expose] public section

/-! # Two proposers in a slot -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type}

/-- **Two proposals.** A slot can have two honest proposers, and a node can receive both proposals.
It takes the votes listed in a proposal only if it received exactly one. It votes for a received
proposal that sits on its head, and for its head if there is none. If both sit on it, either will
do. A proposer builds on its head. -/
def twoProposals : Ballot V B where
  takes _ _ S := {x | ∃ Q, S = {Q} ∧ x ∈ Q.votes}
  builds _ _ H X := X = H
  picks _ _ S H X := (∃ Q ∈ S, Q.parent = H ∧ X = Q.block) ∨ (∀ Q ∈ S, Q.parent ≠ H) ∧ X = H

end Consensus.Layers.Steps.Chain
end
