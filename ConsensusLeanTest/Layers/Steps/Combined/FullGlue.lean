module
public import ConsensusLeanTest.Layers.Steps.Chain.Glue
public import ConsensusLeanTest.Layers.Steps.Combined.Full
public import ConsensusLeanTest.Layers.Steps.ShortLocks.Obligations
public import ConsensusLeanTest.Layers.Steps.TwoProposers.Obligations
public import ConsensusLeanTest.Layers.Steps.Weights.Obligations

public section

/-! # The obligations give the claims of the combination -/

namespace Consensus.Layers.Steps.Full

open Chain ShortLocks TwoProposers Weights

theorem claims (h : ChainWorks) (hn : WeightsCount) (hl : ShortLocking) (hB : ShortBacked)
    (ho : TwoProposals) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k l : Nat}
    (hk : l ≤ k) : Claims V B k l := by
  intro w r P hr
  obtain ⟨l1, l2, l3⟩ := hl V B k l hr.tree hk
  exact h.all hk (hn V w) l1 l2 l3 (hB V B _ r k l hk hr) (ho V B).1 (ho V B).2 hr

end Consensus.Layers.Steps.Full
end
