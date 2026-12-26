module
public import ConsensusLeanTest.Layers.Modules.Node.Link

@[expose] public section

/-! # What has to be proved about the program of a node

For every code that implements a design with backed locks. -/

namespace Consensus.Layers.Modules.Node

/-- **The nodes follow the rules** of the chain and of its proposals. -/
def Follows : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (c : Code V B)
  (D : Design V B), (∀ s, Measure (D.size s)) → 2 ≤ c.life → c.life ≤ c.keep → c.Implements D →
  D.locks.Backed c.life → D.locks.Shrinks → D.locks.Fits c.life →
  ∀ r : Net V B, r.Valid c → (r.chain c).Follows D ∧ (r.proposals c).Rules D (r.chain c)

/-- **The list of locks is right**: although a node stores one block per lock and drops old ones,
the locks that bind it are those of the chain. -/
def LocksKept : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (c : Code V B)
  (D : Design V B), 2 ≤ c.life → c.life ≤ c.keep → c.Implements D → D.locks.Backed c.life →
  ∀ r : Net V B, r.Valid c → ∀ s, ∀ v ∈ r.awake s, ∀ X, (r.chain c).Locked v (s + 1) X ↔
    ∃ Y, (r.state c v (4 * s + 6)).Bound c (s + 1) Y ∧ X ≤ Y

/-- **Good slots are good**: what the network does for messages, it does for stored votes, and the
proposal of the next slot arrives. -/
def GoodSlots : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (c : Code V B)
  (D : Design V B), c.Implements D → ∀ r : Net V B, r.Valid c → ∀ s, r.Good c s →
    (r.chain c).Good D s ∧ ∀ p, r.proposer (s + 1) = some p → ∀ v ∈ r.awake s,
      (r.proposals c).received (s + 1) v = some (r.proposal c s p)

end Consensus.Layers.Modules.Node
end
