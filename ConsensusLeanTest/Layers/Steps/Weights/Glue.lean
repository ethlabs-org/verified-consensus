module
public import ConsensusLeanTest.Layers.Steps.Chain.Glue
public import ConsensusLeanTest.Layers.Steps.Paper.Obligations
public import ConsensusLeanTest.Layers.Steps.Weights.Level
public import ConsensusLeanTest.Layers.Steps.Weights.Obligations

public section

/-! # The obligations give the claims with weights -/

namespace Consensus.Layers.Steps.Weights

open Chain Paper

theorem claims (h : ChainWorks) (hn : WeightsCount) (hl : SlowLocks) (hB : SlowLocksBacked)
    (ho : OneProposal) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat} :
    Claims V B k := by
  intro w r P hr
  obtain ⟨l1, l2, l3⟩ := hl V B k hr.tree
  exact h.all le_rfl (hn V w) l1 l2 l3 (hB V B _ r k hr) (ho V B).1 (ho V B).2 hr

end Consensus.Layers.Steps.Weights
end
