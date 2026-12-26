module
public import ConsensusLeanTest.Layers.Combined.TodayLocks
public import ConsensusLeanTest.Layers.Node.LocksObligations

@[expose] public section

/-! # Still to be proved for today's locks at the node level -/

namespace Consensus.Layers.NodeToday

open Chain Node

/-- Today's rules need only the results of the last `k` slots. -/
def TodayRecent : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (committee : Nat → Set V) (k c : Nat),
    Recent (Today.locks (B := B) size committee k c).writes k

/-- Giving up can happen at any time, if every committee counts for something. -/
def GivingUpMovable : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (committee : Nat → Set V), Counts size →
    (∀ s, 0 < size s (committee s)) → Movable (givingUp (B := B) size committee)

end Consensus.Layers.NodeToday
end
