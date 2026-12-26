module
public import ConsensusLeanTest.Layers.Steps.Node.ShortLocks
public import ConsensusLeanTest.Layers.Steps.Restart.Step
public import ConsensusLeanTest.Layers.Steps.ShortLocks.Rule

@[expose] public section

/-! # Still to be proved for weights and a lifetime at the node level -/

namespace Consensus.Layers.Steps.NodeWeights

open Chain Node

/-- The keeper keeps locks that bind for `l` slots. This is about the keeper alone. -/
def ShortKept : Prop := ∀ (V B : Type) [SemilatticeInf B] [OrderBot B] (k l : Nat), l ≤ k →
  (shortKeeper (V := V) (B := B) k l).Keeps (shortLocks k l)

end Consensus.Layers.Steps.NodeWeights
end
