module
public import ConsensusLeanLayers.Combined.Full
public import ConsensusLeanLayers.ShortLocks.Glue
public import ConsensusLeanLayers.TwoProposers.Obligations
public import ConsensusLeanLayers.Weights.Obligations

public section

/-! # The obligations give the claims of the combination -/

namespace Consensus.Layers.Full

open Chain Paper ShortLocks TwoProposers Weights

theorem claims (hp : Plain.SpecialCase) (h : ChainWorks) (hn : WeightsCount) (hl : SlowLocks)
    (hf : SlowFair) (hw : ShorterWorks) (ho : TwoProposals) {V B : Type} [Finite V]
    [PartialOrder B] [OrderBot B] {k l : Nat} (hk : l ≤ k) : Claims V B k l :=
  fun w r => hp.guarantees (ho V B).1
    (shortClaims h hl hf hw hk (hn V w) (ho V B).1 (fun s _ => (ho V B).2 s) r.core)

end Consensus.Layers.Full
end
