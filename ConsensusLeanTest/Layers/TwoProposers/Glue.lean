module
public import ConsensusLeanTest.Layers.Paper.Glue
public import ConsensusLeanTest.Layers.TwoProposers.Level
public import ConsensusLeanTest.Layers.TwoProposers.Obligations

public section

/-! # The obligations give the claims with two proposers -/

namespace Consensus.Layers.TwoProposers

open Chain Paper

theorem claims (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks) (hf : SlowFair)
    (ho : TwoProposals) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat} :
    Claims V B k := slowClaims h hl hf (hn V) (ho V B).1 fun s _ => (ho V B).2 s

end Consensus.Layers.TwoProposers
end
