module
public import ConsensusLeanTest.Layers.Combined.FastWeights
public import ConsensusLeanTest.Layers.FastLocks.Glue
public import ConsensusLeanTest.Layers.Weights.Obligations

public section

/-! # Fast locks and weights together need nothing new -/

namespace Consensus.Layers.FastWeights

open Chain Paper FastLocks Weights

theorem claims (f : FastWorks) (h : ChainWorks) (hn : WeightsCount) (hl : SlowLocks)
    (hf : SlowFair) (ho : OneProposal) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {k c : Nat} (hc : c ≤ k) : Claims V B k c :=
  fun w _ r => f.claims h hl hf (hn V w) (fun _ _ => Nat.add_le_add_left hc _) (ho V B).1
    (ho V B).2 r (still _).1 fun _ _ => (still _).2 r _

end Consensus.Layers.FastWeights
end
