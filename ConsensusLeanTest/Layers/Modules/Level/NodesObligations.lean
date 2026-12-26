module
public import ConsensusLeanTest.Layers.Modules.Level.Nodes
public import ConsensusLeanTest.Layers.Modules.Level.Paper
public import ConsensusLeanTest.Layers.Modules.Node.Link

@[expose] public section

/-! # What has to be proved about the code of slow locks -/

namespace Consensus.Layers.Modules.Nodes

/-- The stored block stands for all slow locks of its slot. -/
def SlowCoded : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (k : Nat), 1 ≤ k →
  (∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) → (∀ X : B, {Y | Y ≤ X}.Finite) →
  (code k : Node.Code V B).Implements (Paper.design k)

end Consensus.Layers.Modules.Nodes
end
