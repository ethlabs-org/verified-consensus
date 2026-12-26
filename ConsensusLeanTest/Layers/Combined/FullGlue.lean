module
public import ConsensusLeanTest.Layers.Combined.Full
public import ConsensusLeanTest.Layers.ShortLocks.Glue
public import ConsensusLeanTest.Layers.TwoProposers.Obligations
public import ConsensusLeanTest.Layers.Weights.Obligations

public section

/-! # The obligations give the claims of the combination -/

namespace Consensus.Layers.Full

open Chain Paper ShortLocks TwoProposers Weights

theorem claims (h : ChainWorks) (hn : WeightsCount) (hl : SlowLocks) (hf : SlowFair)
    (hw : ShorterWorks) (ho : TwoProposals) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {k l : Nat} (hk : l ≤ k) : Claims V B k l := fun w =>
  shortClaims h hl hf hw hk (hn V w) (ho V B).1 fun s _ => (ho V B).2 s

end Consensus.Layers.Full
end
