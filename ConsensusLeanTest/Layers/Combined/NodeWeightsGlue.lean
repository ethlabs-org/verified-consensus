module
public import ConsensusLeanTest.Layers.Combined.NodeWeights
public import ConsensusLeanTest.Layers.Combined.NodeWeightsObligations
public import ConsensusLeanTest.Layers.Node.Glue
public import ConsensusLeanTest.Layers.ShortLocks.Glue
public import ConsensusLeanTest.Layers.Weights.Obligations

public section

/-! # The claims carry down with weights and a lifetime -/

namespace Consensus.Layers.NodeWeights

open Chain Node Paper ShortLocks Weights

theorem claims (h : NodesWork) (hc : ChainWorks) (hK : ShortKept) (hn : WeightsCount)
    (hl : SlowLocks) (hf : SlowFair) (hw : ShorterWorks) (ho : OneProposal) {V B : Type} [Finite V]
    [SemilatticeInf B] [OrderBot B] (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) {k l : Nat}
    (hk : l ≤ k) : Claims V B k l := by
  intro w r hr
  obtain ⟨h1, h2⟩ := h.down (hn V w) (ho V B).1 (hK V B k l hk) fin hr
  exact h2.guarantees
    (shortClaims hc hl hf hw hk (hn V w) (ho V B).1 (fun s _ => (ho V B).2 s) _ h1)

end Consensus.Layers.NodeWeights
end
