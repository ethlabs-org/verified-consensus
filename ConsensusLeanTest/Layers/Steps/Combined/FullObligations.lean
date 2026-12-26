module
public import ConsensusLeanTest.Layers.Steps.FastLocks.Obligations
public import ConsensusLeanTest.Layers.Steps.ShortLocks.Rule

@[expose] public section

/-! # Still to be proved for fast locks on top of short ones -/

namespace Consensus.Layers.Steps.Full

open Chain

/-- Short locks are steady. The number that matters is `k`, not the lifetime. -/
def ShortSteady : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (k l c : Nat), c ≤ k →
  FastLocks.Steady (shortLocks (V := V) (B := B) k l) c

end Consensus.Layers.Steps.Full
end
