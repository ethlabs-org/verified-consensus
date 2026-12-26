module
public import ConsensusLeanTest.Layers.Modules.Node.Run
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksCode

@[expose] public section

/-! # Goldilocks with nodes: the available chain

The program of `Node/Program` with the code of slow locks. -/

namespace Consensus.Layers.Modules.Nodes

/-- **The claims.** -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat), 2 ≤ k →
  Meets (Node.system (Slow.code (V := V) (B := B) k)) (Node.terms (Slow.code k))

end Consensus.Layers.Modules.Nodes
end
