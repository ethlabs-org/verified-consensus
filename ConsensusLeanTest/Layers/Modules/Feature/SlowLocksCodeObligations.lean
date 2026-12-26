module
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksCode
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Restart.Link

@[expose] public section

/-! # What has to be proved about the code of slow locks -/

namespace Consensus.Layers.Modules.Slow

/-- The stored block stands for all slow locks of its slot. -/
def Coded : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (k : Nat), 1 ≤ k →
  (∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) → (∀ X : B, {Y | Y ≤ X}.Finite) →
  (code k : Node.Code V B).Implements (.plain (slow k))

end Consensus.Layers.Modules.Slow
end
