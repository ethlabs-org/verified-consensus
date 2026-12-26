module
public import ConsensusLeanTest.Layers.Chain.Glue
public import ConsensusLeanTest.Layers.Paper.Obligations
public import ConsensusLeanTest.Layers.ShortLocks.Level
public import ConsensusLeanTest.Layers.ShortLocks.Obligations

public section

/-! # The obligations give the claims with a shorter lifetime -/

namespace Consensus.Layers.ShortLocks

open Chain Paper

theorem claims (h : ChainWorks) (hn : NumbersCount) (hl : ShortLocking) (hB : ShortBacked)
    (ho : OneProposal) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k l : Nat}
    (hk : l ≤ k) : Claims V B k l := by
  intro r P hr
  obtain ⟨l1, l2, l3⟩ := hl V B k l hr.tree hk
  exact h.all (hn V) l1 l2 l3 (hB V B _ r k l hk hr) (ho V B).1 (ho V B).2 hr

end Consensus.Layers.ShortLocks
end
