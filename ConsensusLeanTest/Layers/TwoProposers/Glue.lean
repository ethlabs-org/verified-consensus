module
public import ConsensusLeanTest.Layers.Paper.Glue
public import ConsensusLeanTest.Layers.TwoProposers.Level
public import ConsensusLeanTest.Layers.TwoProposers.Obligations

public section

/-! # The obligations give the claims with two proposers -/

namespace Consensus.Layers.TwoProposers

open Chain Paper

theorem claims (hp : Plain.SpecialCase) (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks)
    (hf : SlowFair) (ho : TwoProposals) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {k : Nat} : Claims V B k := fun r => hp.guarantees (ho V B).1
      (slowClaims h hl hf (hn V) (ho V B).1 (fun s _ => (ho V B).2 s) r.core)

end Consensus.Layers.TwoProposers
end
