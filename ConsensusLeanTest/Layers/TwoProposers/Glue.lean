module
public import ConsensusLeanTest.Layers.Chain.Glue
public import ConsensusLeanTest.Layers.Paper.Obligations
public import ConsensusLeanTest.Layers.TwoProposers.Level
public import ConsensusLeanTest.Layers.TwoProposers.Obligations

public section

/-! # The obligations give the claims with two proposers -/

namespace Consensus.Layers.TwoProposers

open Chain Paper

theorem claims (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks) (hB : SlowLocksBacked)
    (ho : TwoProposals) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat} :
    Claims V B k := by
  intro r P hr
  obtain ⟨l1, l2, l3⟩ := hl V B k hr.tree
  exact h.all (hn V) l1 l2 l3 (hB V B _ r k hr) (ho V B).1 (ho V B).2 hr

end Consensus.Layers.TwoProposers
end
