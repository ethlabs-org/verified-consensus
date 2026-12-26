module
public import ConsensusLeanTest.Layers.Paper.Glue
public import ConsensusLeanTest.Layers.Weights.Level
public import ConsensusLeanTest.Layers.Weights.Obligations

public section

/-! # The obligations give the claims with weights -/

namespace Consensus.Layers.Weights

open Chain Paper

theorem claims (hp : Plain.SpecialCase) (h : ChainWorks) (hn : WeightsCount) (hl : SlowLocks)
    (hf : SlowFair) (ho : OneProposal) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {k : Nat} : Claims V B k := fun w r => hp.guarantees (ho V B).1
      (slowClaims h hl hf (hn V w) (ho V B).1 (fun s _ => (ho V B).2 s) r.core)

end Consensus.Layers.Weights
end
