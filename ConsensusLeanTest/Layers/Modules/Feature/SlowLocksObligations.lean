module
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

@[expose] public section

/-! # What has to be proved about slow locks -/

namespace Consensus.Layers.Modules.Slow

/-- New slow locks fit the locks still held, if none lasts more than `k` slots. -/
def Fits : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (k : Nat), 2 ≤ k →
  (slow k : LockRule V B).Fits k

/-- In a good slot every result is on one chain with what all voted for. -/
def Steady : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat)
  (D : Design V B), (∀ s, Measure (D.size s)) → (slow k : LockRule V B).Steady D (fun _ => True) k

end Consensus.Layers.Modules.Slow
end
