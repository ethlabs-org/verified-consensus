module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Rules

@[expose] public section

/-! # Proposing: one proposer in a slot -/

namespace Consensus.Slate.Voting

variable {V B : Type}

/-- **One proposer.** A voter looks at a proposal only if it is the only one that it received in the
slot. It uses the votes after 3 delays, and those that the proposal lists and it has after 5. It
votes for the proposal if it sits on its head, and else for the head. -/
def one : Proposing V B where
  view r v s :=
    r.seen v s 3 ∪ {x | x ∈ r.seen v s 5 ∧ ∃ P, r.received (s + 1) v = {P} ∧ x ∈ P.votes}
  casts r s v H :=
    (∃ P, r.received (s + 1) v = {P} ∧ P.parent = H ∧ r.vote (s + 1) v = P.block) ∨
      (∀ P, r.received (s + 1) v = {P} → P.parent ≠ H) ∧ r.vote (s + 1) v = H
  allowed r := ∀ s, (r.leaders s).Subsingleton
  led r s b := ∃ q P, (q, P) ∈ r.leaders s ∧ P.block = b

end Consensus.Slate.Voting

end
