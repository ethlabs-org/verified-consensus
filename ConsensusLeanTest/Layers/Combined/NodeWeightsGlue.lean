module
public import ConsensusLeanTest.Layers.Combined.NodeWeights
public import ConsensusLeanTest.Layers.Combined.NodeWeightsObligations
public import ConsensusLeanTest.Layers.Node.Glue
public import ConsensusLeanTest.Layers.ShortLocks.Obligations
public import ConsensusLeanTest.Layers.Weights.Obligations

public section

/-! # The claims carry down with weights and a lifetime -/

namespace Consensus.Layers.NodeWeights

open Chain Node Paper ShortLocks Weights

theorem claims (h : NodesWork) (hc : ChainWorks) (hK : ShortKept) (hn : WeightsCount)
    (hl : ShortLocking) (hB : ShortBacked) (ho : OneProposal) {V B : Type} [Finite V]
    [SemilatticeInf B] [OrderBot B] (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) {k l : Nat}
    (hk : l ≤ k) : Claims V B k l := by
  intro w r hr
  obtain ⟨h1, h2⟩ := h.down (locks := shortLocks k l) (hn V w) (hK V B k l hk) fin hr
  obtain ⟨l1, l2, l3⟩ := hl V B k l h1.tree hk
  obtain ⟨-, a, b, c⟩ := hc.all (hn V w) l1 l2 l3 (hB V B _ _ k l hk h1) (ho V B).1 (ho V B).2 h1
  exact ⟨fun g => h2.safe (a g), fun g => h2.live (b g), h2.survives c⟩

end Consensus.Layers.NodeWeights
end
