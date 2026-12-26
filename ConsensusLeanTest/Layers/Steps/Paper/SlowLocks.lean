module
public import ConsensusLeanTest.Layers.Steps.Chain.Run

@[expose] public section

/-! # Slow locks, one vote each, one proposer -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **A slow lock.** A node is locked on `X` in slot `s` if its results in `k` slots in a row
extended `X`, and the last of these slots, `j`, is at most `k` slots ago. The result of `j` is known
only in the middle of slot `j + 1`, so the lock binds votes in slots `j + 2` to `j + k`. Locks need
`k ≥ 2`. -/
def slowLocks (k : Nat) (n : Nat → Note V B) (s : Nat) : Set B :=
  {X | ∃ j, j + 2 ≤ s ∧ s ≤ j + k ∧ k ≤ j + 1 ∧
    ∀ i, j < i + k → i ≤ j → ∃ R, (n i).result = some R ∧ X ≤ R}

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
