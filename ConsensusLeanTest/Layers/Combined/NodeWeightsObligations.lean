module
public import ConsensusLeanTest.Layers.Node.ShortLocks
public import ConsensusLeanTest.Layers.Restart.Step
public import ConsensusLeanTest.Layers.ShortLocks.Rule
public import ConsensusLeanTest.Layers.Paper.SlowLocks

@[expose] public section

/-! # Still to be proved for weights and a lifetime at the node level -/

namespace Consensus.Layers.NodeWeights

open Chain Node

/-- The keeper keeps locks that bind for `l` slots. This is about the keeper alone. -/
def ShortKept : Prop := ∀ (V B : Type) [SemilatticeInf B] [OrderBot B] (k l : Nat), l ≤ k →
  (shortKeeper (V := V) (B := B) k l).Keeps { writes := (slowLocks k).upTo l }

end Consensus.Layers.NodeWeights
end
