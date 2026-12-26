module
public import ConsensusLeanTest.Layers.Modules.Node.Link
public import ConsensusLeanTest.Layers.Modules.Restart.Link
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

@[expose] public section

/-! # What has to be proved about the program of a node -/

namespace Consensus.Layers.Modules.Node

/-- **The nodes follow the rules** of the chain and of its proposals, for every code that
implements a design with the laws of locks. -/
def Follows : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (c : Code V B)
  (D : Design V B), (∀ s, Measure (D.size s)) → 2 ≤ c.life → c.life ≤ c.keep → c.Implements D →
  D.locks.Backed c.life → D.locks.Shrinks → D.locks.Fits c.life → D.locks.Rooted c.keep →
  ∀ r : Net V B, r.Valid c →
    (r.chain c).Follows c.restarting ∧ (r.proposals c).Rules c.restarting (r.chain c)

/-- **The list of locks is right**: after a slot in which it took part, a node has stored the locks
that a node of the chain remembers. -/
def SameLocks : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (c : Code V B) (r : Net V B),
  ∀ s, ∀ v ∈ r.awake s,
    (r.state c v (4 * s + 6)).locks = (memory c (r.chain c).awake (r.chain c).result v s).locks

/-- **Good slots are good**: what the network does for messages, it does for stored votes, and the
proposal of the next slot arrives. -/
def GoodSlots : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (c : Code V B)
  (r : Net V B), r.Valid c → ∀ s, r.Good c s → (r.chain c).Good c.restarting s ∧
    ∀ p, r.proposer (s + 1) = some p → ∀ v ∈ r.awake s,
      (r.proposals c).received (s + 1) v = some (r.proposal c s p)

end Consensus.Layers.Modules.Node
end
