module
public import ConsensusLeanTest.Layers.Steps.Chain.Votes

@[expose] public section

/-! # One proposer in a slot -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type}

/-- **One proposal.** A node uses a proposal only if it received no other. It takes the votes listed
there. It votes for the proposal if this sits on its head, and else for its head. A proposer builds
on its head. -/
def oneProposal : Ballot V B where
  takes _ _ S := {x | ∃ Q, S = {Q} ∧ x ∈ Q.votes}
  builds _ _ H X := X = H
  picks _ _ S H X := (∃ Q, S = {Q} ∧ Q.parent = H ∧ X = Q.block) ∨
    (∀ Q, S = {Q} → Q.parent ≠ H) ∧ X = H

end Consensus.Layers.Steps.Chain
end
