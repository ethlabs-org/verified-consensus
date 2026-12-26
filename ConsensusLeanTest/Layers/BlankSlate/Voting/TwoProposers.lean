module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Rules

@[expose] public section

/-! # Proposing: up to two proposers in a slot -/

namespace Consensus.Slate.Voting

variable {V B : Type}

/-- **Up to two proposers.** A slot can have up to two honest proposers, and a node can receive
both proposals. It uses the votes listed in a proposal only if it received exactly one. It votes for
a received proposal that sits on its head, either one if both do, and for its head if none does. -/
def two : Proposing V B where
  view r v s :=
    r.seen v s 3 ∪ {x | x ∈ r.seen v s 5 ∧ ∃ P, r.received (s + 1) v = {P} ∧ x ∈ P.votes}
  casts r s v H :=
    (∃ P ∈ r.received (s + 1) v, P.parent = H ∧ r.vote (s + 1) v = P.block) ∨
      (∀ P ∈ r.received (s + 1) v, P.parent ≠ H) ∧ r.vote (s + 1) v = H
  allowed r := ∀ s, (r.leaders s).encard ≤ 2
  led r s b := ∃ q P, r.leaders s = {(q, P)} ∧ P.block = b

end Consensus.Slate.Voting

end
