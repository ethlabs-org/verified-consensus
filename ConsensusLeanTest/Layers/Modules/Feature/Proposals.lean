module
public import ConsensusLeanTest.Layers.Modules.Chain.Terms

@[expose] public section

/-! # One proposer in every slot

At the start of a slot its proposer sends a new block on its head, and lists the votes on which this
head rests. With these votes the voters find the same head, and vote for the block. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- What a proposer sends: its block, the block below it, and the votes of the slot before that it
has seen. -/
structure Proposal (V B : Type) where
  block : B
  parent : B
  votes : Votes V B

/-- The proposals of a run. -/
structure Proposals (V B : Type) where
  /-- The proposal that a node has received in the slot, if it is the only one. -/
  received : Nat → V → Option (Proposal V B)
  /-- The slot's proposer and its proposal, if the proposer is honest and awake. -/
  leader : Nat → Option (V × Proposal V B)

/-- **The rules of proposing and voting.** -/
structure Proposals.Rules (q : Proposals V B) (D : Design V B) (r : Run V B) : Prop where
  /-- A proposal is a new block on its parent. -/
  onParent : ∀ s v P, q.received s v = some P → P.parent < P.block
  /-- A node takes over the votes that the proposal lists. -/
  lists : ∀ s v, r.listed s v = {x | ∃ P, q.received s v = some P ∧ x ∈ P.votes}
  /-- **Voting**: for the proposal if it sits on the voter's head, and else for the head. -/
  votes : ∀ s, ∀ v ∈ r.voters (s + 1),
    (∃ P, q.received (s + 1) v = some P ∧ P.parent = r.head (s + 1) v ∧
      r.vote (s + 1) v = P.block) ∨
    (∀ P, q.received (s + 1) v = some P → P.parent ≠ r.head (s + 1) v) ∧
      r.vote (s + 1) v = r.head (s + 1) v
  /-- **Proposing**: an honest proposer builds on its head, and lists the votes it has seen. -/
  proposes : ∀ s p P, q.leader (s + 1) = some (p, P) → p ∈ r.awake s ∧
    P.votes = r.seen p s 4 ∧ r.Head D p s P.votes P.parent

/-- A run of the chain with one proposer in every slot. -/
structure Led (D : Design V B) where
  chain : Run V B
  proposals : Proposals V B
  follows : chain.Follows D
  proposed : proposals.Rules D chain

/-- **What is due**: if slot `s` is in a calm period, and the proposer of slot `s + 1` is honest and
awake and its proposal arrives, every awake node confirms the new block in that slot. How often that
happens is not part of the model. -/
def Led.Due {D : Design V B} (p : Calm V B) (r : Led D) (X : B) (v : V) (t : Nat) : Prop :=
  ∃ g s u P, t = s + 1 ∧ p r.chain g s ∧ r.proposals.leader (s + 1) = some (u, P) ∧
    (∀ w ∈ r.chain.awake s, r.proposals.received (s + 1) w = some P) ∧
    v ∈ r.chain.awake (s + 1) ∧ X = P.block

end Consensus.Layers.Modules
end
