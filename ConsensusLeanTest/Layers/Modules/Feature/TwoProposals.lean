module
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals

@[expose] public section

/-! # Up to two proposers in a slot

As `Feature/Proposals`, but a slot can have two honest proposers, and a node can receive both
proposals. It takes over the votes that a proposal lists only if it received exactly one. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- The proposals of a run. -/
structure TwoProposals (V B : Type) where
  /-- The proposals that a node has received in the slot. -/
  received : Nat → V → Set (Proposal V B)
  /-- The honest proposers of the slot that are awake, with their proposals. -/
  leaders : Nat → Set (V × Proposal V B)

/-- **The rules of proposing and voting.** -/
structure TwoProposals.Rules (q : TwoProposals V B) (D : Design V B) (r : Run V B) : Prop where
  atMostTwo : ∀ s, (q.leaders s).encard ≤ 2
  /-- A proposal is a new block on its parent. -/
  onParent : ∀ s v, ∀ P ∈ q.received s v, P.parent < P.block
  lists : ∀ s v, r.listed s v = {x | ∃ P, q.received s v = {P} ∧ x ∈ P.votes}
  /-- **Voting**: for a proposal that sits on the voter's head, and for the head if there is none.
  If both do, the voter may choose. -/
  votes : ∀ s, ∀ v ∈ r.voters (s + 1),
    (∃ P ∈ q.received (s + 1) v, P.parent = r.head (s + 1) v ∧ r.vote (s + 1) v = P.block) ∨
    (∀ P ∈ q.received (s + 1) v, P.parent ≠ r.head (s + 1) v) ∧
      r.vote (s + 1) v = r.head (s + 1) v
  /-- **Proposing**: an honest proposer builds on its head, and lists the votes it has seen. -/
  proposes : ∀ s p P, (p, P) ∈ q.leaders (s + 1) → p ∈ r.awake s ∧
    P.votes = r.seen p s 4 ∧ D.head r p s P.votes P.parent

/-- A run of the chain with up to two proposers in a slot. -/
structure CoLed (D : Design V B) where
  chain : Run V B
  proposals : TwoProposals V B
  follows : chain.Follows D
  proposed : proposals.Rules D chain

/-- **What is due**: as with one proposer, in slots that have only one, if nodes receive no other
proposal. -/
def CoLed.Due {D : Design V B} (p : Calm V B) (r : CoLed D) (X : B) (v : V) (t : Nat) : Prop :=
  ∃ g s u P, t = s + 1 ∧ p r.chain g s ∧ r.proposals.leaders (s + 1) = {(u, P)} ∧
    (∀ w ∈ r.chain.awake s, r.proposals.received (s + 1) w = {P}) ∧
    v ∈ r.chain.awake (s + 1) ∧ X = P.block

end Consensus.Layers.Modules
end
