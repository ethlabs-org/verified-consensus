module
public import ConsensusLeanLayers.Chain.Combine
public import ConsensusLeanLayers.FastLocks.AddsUp
public import ConsensusLeanLayers.FastLocks.Rule
public import ConsensusLeanLayers.GiveUp.Rule
public import ConsensusLeanLayers.Paper.SlowLocks

@[expose] public section

/-! # Today's locks -/

namespace Consensus.Layers.Today

open Chain

/-- **Today's locks.** Slow locks rest on `k` results in a row. Fast locks add `c` slots each, and
none binds for more than `k` slots. A lock moves back when half of the committee opposes it. The
limits of a node are not part of this: `Locks.within` applies them to any locks. -/
noncomputable def locks {V B : Type} [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
    (committee : Nat → Set V) (k c : Nat) : Locks V B where
  writes := (slowLocks k).and (fastLocks size committee (addsUp k c))
  moves _ := givingUp size committee

end Consensus.Layers.Today
end
