module
public import ConsensusLeanTest.Layers.Chain.Weight
public import ConsensusLeanTest.Layers.Combined.TodayLocks
public import ConsensusLeanTest.Layers.Node.Locks
public import ConsensusLeanTest.Layers.Node.Network
public import ConsensusLeanTest.Layers.Paper.OneProposal

@[expose] public section

/-! # The node level with today's locks

Nodes with messages keep slow locks and fast locks, whose expiry adds up. Before each vote a node
moves its locks back if half of the committee opposes them, and remembers where they are. -/

namespace Consensus.Layers.NodeToday

open Node

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol**, counted by weight. The keeper remembers `k` results. -/
noncomputable def goldilocks (k c : Nat) (w : Nat → V → Nat) (committee : Nat → Set V) :
    Parts V B :=
  let size := fun s => weight (w s)
  ⟨size, lockKeeper k (Today.locks size committee k c).writes (Chain.givingUp size committee),
    Chain.oneProposal⟩

/-- **What is claimed**: the same as with fast locks and weights at the paper level, if every
committee has some weight. -/
def Claims (k c : Nat) : Prop := ∀ (w : Nat → V → Nat) (committee : Nat → Set V),
  let P := goldilocks V B k c w committee
  (∀ s, 0 < P.size s (committee s)) → ∀ r : Run P, r.Follows →
    r.outcome.Guarantees k k (recovers := False)
      (outages := ∀ s, 2 * P.size s (r.others s) < P.size s (committee s))

end Consensus.Layers.NodeToday
end
