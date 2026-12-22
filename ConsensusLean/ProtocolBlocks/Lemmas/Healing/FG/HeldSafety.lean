module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client

/-! Crossing sets with a fault bound: G1.1 and G1.2 at two reachable stores from a premise
that held attestations with a signer in `V` are not slashable, and that premise over an FG trace
(`held_atts_safe`). The Goldilocks proofs use these declarations directly. -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

section

open Consensus.Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- Conflicting held justifications select actual certificates whose compatibility and
fault budgets cannot all hold. Consumers discharge only these selected tests. -/
theorem FGStoreExecution.J_eq_or_budget_failure {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} {st₁ st₂ : Store P ACP}
    (C₁ : FGStoreExecution E acp₀ st₁) (C₂ : FGStoreExecution E acp₀ st₂)
    (hg₁ : P.genesisBlock acp₀ ∈ st₁.tree) (hg₂ : P.genesisBlock acp₀ ∈ st₂.tree)
    (F : Finset (Fin P.n))
    (hsafe : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) →
      (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) → a.val ∉ F → ¬ FG.slashable a b)
    {B B' : NodeBlock P ACP} (hB : B ∈ st₁.tree) (hB' : B' ∈ st₂.tree)
    (he : (st₁.σ B.root).hj = (st₂.σ B'.root).hj) :
    (st₁.σ B.root).J = (st₂.σ B'.root).J ∨
      ∃ i j Q₁ Q₂,
        E.CountedQuorum ((C₁.chains B.root).map C₁.embed) i Q₁ ∧
        E.CountedQuorum ((C₂.chains B'.root).map C₂.embed) j Q₂ ∧
        ¬ (K.Compat i j ∧ (K.model i).Ok F ∧ (K.model j).Ok F) := by
  classical
  by_cases heJ : (st₁.σ B.root).J = (st₂.σ B'.root).J
  · exact Or.inl heJ
  obtain ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, hw⟩ :=
    C₁.justified_crossing C₂ hg₁ hg₂ hB hB' he heJ
  refine Or.inr ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, ?_⟩
  rintro ⟨hc, hf₁, hf₂⟩
  have hq₁ := ((E.countedQuorum_iff _ _ _).1 hQ₁)
  have hq₂ := ((E.countedQuorum_iff _ _ _).1 hQ₂)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₁⟩ := hq₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₂⟩ := hq₂
  obtain ⟨v, hv, hvF⟩ := K.shareAcross i j F Q₁ Q₂ hc hf₁ hf₂ hq₁ hq₂
  obtain ⟨a, ⟨Y, hY, _, ha⟩, b, ⟨Y', hY', _, hb⟩, hav, hab⟩ := hw v hv
  exact hsafe a b ⟨Y, hY, ha⟩ ⟨Y', hY', hb⟩ (hav ▸ hvF) hab

/-- A finalized block off a higher held chain selects actual incompatible or over-budget
certificates, rather than imposing a budget on every prefix of either chain. -/
theorem FGStoreExecution.finalized_anc_or_budget_failure {ι : Type}
    {K : QuorumFamily ι P.n} {E : FGExecution P.fg K} {st₁ st₂ : Store P ACP}
    (C₁ : FGStoreExecution E acp₀ st₁) (C₂ : FGStoreExecution E acp₀ st₂)
    (hg₁ : P.genesisBlock acp₀ ∈ st₁.tree) (hg₂ : P.genesisBlock acp₀ ∈ st₂.tree)
    {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) (F : Finset (Fin P.n))
    (hsafe : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) →
      (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) → a.val ∉ F → ¬ FG.slashable a b)
    {X Z W : NodeBlock P ACP} (hX : X ∈ st₁.tree) (hZ : Z ∈ st₁.tree)
    (hZr : Z.root = (st₁.σ X.root).F) (hW : W ∈ st₂.tree)
    (hlt : (st₁.σ X.root).hF < (st₂.σ W.root).h) :
    st₂.Anc Z W ∨ ∃ i j Q₁ Q₂,
      E.CountedQuorum ((C₁.chains X.root).map C₁.embed) i Q₁ ∧
      E.CountedQuorum ((C₂.chains W.root).map C₂.embed) j Q₂ ∧
      ¬ (K.Compat i j ∧ (K.model i).Ok F ∧ (K.model j).Ok F) := by
  classical
  by_cases hanc : st₂.Anc Z W
  · exact Or.inl hanc
  obtain ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, hw⟩ :=
    C₁.finalized_crossing C₂ hg₁ hg₂ hX hZr hW hlt fun Y hY hYW hYr =>
      hanc (hU.1 (hsub₂ hY) (hsub₁ hZ) hYr ▸ hYW)
  refine Or.inr ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, ?_⟩
  rintro ⟨hc, hf₁, hf₂⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₁⟩ :=
    ((E.countedQuorum_iff _ _ _).1 hQ₁)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₂⟩ :=
    ((E.countedQuorum_iff _ _ _).1 hQ₂)
  obtain ⟨v, hv, hvF⟩ := K.shareAcross i j F Q₁ Q₂ hc hf₁ hf₂ hq₁ hq₂
  obtain ⟨a, ⟨Y, hY, _, ha⟩, b, ⟨Y', hY', _, hb⟩, hav, hab⟩ := hw v hv
  exact hsafe a b ⟨Y, hY, ha⟩ ⟨Y', hY', hb⟩ (hav ▸ hvF) hab

end

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
  {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- An attestation on a block held by an honest store, with an honest signer, was signed before
the cut. -/
private theorem held_att_signed {law : OnBlockLaw P ACP}
    (hr : FGLocalRunWith law acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {a : FG.Att P.n} (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hav : a.val ∈ H) : ∃ k < i, tr.SignAt a.val k a := by
  obtain ⟨X, hX, haX⟩ := ha
  rcases Store.tree_accepted hr hy hX with rfl | ⟨k, hk, hacc⟩
  · cases haX
  · obtain ⟨k', hk', hs⟩ := hr.unforgeable y hy k a ⟨_, hacc, haX⟩ hav
    exact ⟨k', by omega, hs⟩

/-- Held-attestation safety uses the actual signing history, independently of the block law.
The serialized inputs must be certified by the concrete execution, not stock reachability. -/
theorem held_atts_safeWith {law : OnBlockLaw P ACP}
    (hr : FGLocalRunWith law acp₀ H U tr)
    (signed : ∀ v ∈ H, ∀ cut, ∃ inputs, FG.EntryInputs P.fg inputs ∧
      ∀ k < cut, ∀ a, tr.SignAt v k a → a ∈ (FG.Record.run v FG.Record.empty inputs).2)
    {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H)
    (i j : Nat) (a b : FG.Att P.n) (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hb : ∃ Y ∈ (tr.store z j).tree, b ∈ Y.fgPayload) (hav : a.val ∈ H) :
    ¬ FG.slashable a b := fun hab => by
  obtain ⟨inputs, hin, hrun⟩ := signed a.val hav (i + j)
  obtain ⟨k, hk, hka⟩ := held_att_signed hr hy ha hav
  obtain ⟨l, hl, hlb⟩ := held_att_signed hr hz hb (hab.1 ▸ hav)
  rw [← hab.1] at hlb
  exact FG.client_safety P.fg a.val inputs hin a (hrun k (by omega) a hka) b
    (hrun l (by omega) b hlb) hab

/-- **Honest held attestations are not slashable.** The stock execution supplies its serialized
client history; the structural provenance argument is shared with other block laws. -/
theorem held_atts_safe (hr : FGLocalRun acp₀ H U tr) {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H)
    (i j : Nat) (a b : FG.Att P.n) (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hb : ∃ Y ∈ (tr.store z j).tree, b ∈ Y.fgPayload) (hav : a.val ∈ H) :
    ¬ FG.slashable a b :=
  held_atts_safeWith hr (fun _ hv cut => Store.signed_run hr hv cut) hy hz i j a b ha hb hav

end

end

end Consensus.ProtocolBlocks

end
