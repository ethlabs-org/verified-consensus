module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Certificates
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Sigma

@[expose] public section

/-! # What the store proofs use about the FG quorum rule

A store proof has no run, so it takes the two facts about the certificates on held chains that a run
gives through `FaultyFail` and `CertsAgree` (`Milestones/Spec/Run/Growing/QuorumFacts`). -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type}

/-- Every certificate on a held chain has a signer with an attestation in `G`: whatever else (`R`)
the attestations of its signers satisfy, one of them is in `G`. In a run, `G` says that the signer
signed while honest. -/
def CertRows (st : Store P ACP) (G : FG.Att P.n → Prop) : Prop :=
  ∀ ⦃W : NodeBlock P ACP⦄, W ∈ st.tree → ∀ {d D S} {R : FG.Att P.n → Prop},
    d ++ [D] <+: (st.σ W.root).chain → P.fg.quorum.On (d ++ [D]) S →
    (∀ v ∈ S, ∃ a ∈ P.fg.chainAtts (d ++ [D]), a.val = v ∧ R a) →
    ∃ Z ∈ st.tree, st.Anc Z W ∧ ∃ a ∈ Z.fgPayload, R a ∧ G a

/-- The certificates on the chains of two stores agree: a finality count of `st₁` names the block of
every certificate of `st₂` that leaves its height, and two justifications of one height name one
block. -/
structure CertsAgreeWith (st₁ st₂ : Store P ACP) : Prop where
  final : ∀ {X W c B d D j x x' S T}, X ∈ st₁.tree → W ∈ st₂.tree →
    c ++ [B] <+: (st₁.σ X.root).chain → d ++ [D] <+: (st₂.σ W.root).chain →
    P.fg.FinalizesBy c B j x S → P.fg.LeavesBy d D j x' T → x = x'
  justified : ∀ {X W c B d D j x x' S T}, X ∈ st₁.tree → W ∈ st₂.tree →
    c ++ [B] <+: (st₁.σ X.root).chain → d ++ [D] <+: (st₂.σ W.root).chain →
    P.fg.JustifiesBy c B j x S → P.fg.JustifiesBy d D j x' T → x = x'

end Consensus.Goldilocks.Store

end
