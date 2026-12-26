module
public import ConsensusLeanTest.Layers.Steps.Combined.FastWeights
public import ConsensusLeanTest.Layers.Steps.FastLocks.Glue
public import ConsensusLeanTest.Layers.Steps.Weights.Obligations

public section

/-! # Fast locks and weights together need nothing new -/

namespace Consensus.Layers.Steps.FastWeights

open Chain Paper FastLocks Weights

theorem claims (f : FastWorks) (h : ChainWorks) (hn : WeightsCount) (hl : SlowLocks)
    (hB : SlowLocksBacked) (ho : OneProposal) (hs : SlowSteady) {V B : Type} [Finite V]
    [PartialOrder B] [OrderBot B] {k c : Nat} (hc : c ≤ k) : Claims V B k c := by
  intro w committee r P hr
  obtain ⟨l1, -, l3⟩ := hl V B k hr.tree
  have hC := h.counting V B _ r (hn V w) hr
  exact f.claims h (hn V w) hc l1 (hs V B k c hc) l3 (ho V B).1 (ho V B).2
    (hB V B _ r k hr hC (h.chooses V B _ _ _ r hC).1) hr

end Consensus.Layers.Steps.FastWeights
end
