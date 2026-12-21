module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Certificates
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldChains

public section

/-! # Certificates on held chains, for any quorum rule

The chain that a held block's state records is made of held blocks: a prefix of it is the chain of a
held ancestor. So a certificate on the chain of a held block has a held parent, whose state its test
read. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- Held blocks on the entry of `W` test their next block by the same quorums as `W`. -/
def _root_.Consensus.Goldilocks.Store.SameEntryAs (st : Store P ACP)
    (W : NodeBlock P ACP) : Prop :=
  ∀ A ∈ st.tree, (st.σ A.root).h = (st.σ W.root).h → (st.σ A.root).Th = (st.σ W.root).Th →
    ∀ S, P.fg.quorum.On (st.σ A.root).chain S → P.fg.quorum.On (st.σ W.root).chain S

theorem _root_.Consensus.Goldilocks.Store.sameEntryAs_iff {W : NodeBlock P ACP} :
    st.SameEntryAs W ↔ ∀ A ∈ st.tree, (st.σ A.root).h = (st.σ W.root).h →
      (st.σ A.root).Th = (st.σ W.root).Th → ∀ S, P.fg.quorum.On (st.σ A.root).chain S →
        P.fg.quorum.On (st.σ W.root).chain S := by rfl

/-- The state of a held block is certified on the chain that it records. -/
theorem held_certified (hr : st.Reachable acp₀) {B : NodeBlock P ACP} (hB : B ∈ st.tree) :
    P.fg.chainState (st.σ B.root).chain = some (st.σ B.root) ∧
      P.fg.Certified (st.σ B.root).chain (st.σ B.root) := by
  obtain ⟨c, hc, -⟩ := held_chain hr hB
  have h := P.fg.certified hc
  rw [h.chain_eq]
  exact ⟨hc, h⟩

/-- An attestation on the chain that a held block's state records is in a held block below it. -/
theorem held_chainAtts (hr : st.Reachable acp₀) {B : NodeBlock P ACP} (hB : B ∈ st.tree)
    {a : FG.Att P.n} (ha : a ∈ P.fg.chainAtts (st.σ B.root).chain) :
    ∃ Y ∈ st.tree, st.Anc Y B ∧ a ∈ Y.fgPayload := by
  obtain ⟨c, hc, -, h⟩ := held_chain hr hB
  exact h a ((P.fg.certified hc).chain_eq ▸ ha)

/-- A held child records its parent's chain and itself. -/
theorem held_chain_step (hr : st.Reachable acp₀) {A B : NodeBlock P ACP} (hA : A ∈ st.tree)
    (hB : B ∈ st.tree) (hp : B.parent = some A.root) :
    (st.σ B.root).chain = (st.σ A.root).chain ++ [B.fgView] := by
  obtain ⟨-, -, -, ht⟩ := hr.step_σ hB hp
  have h := P.fg.chainState_append (st.σ A.root).chain B.fgView
  rw [(held_certified hr hA).1] at h
  exact (P.fg.certified (h.trans ht)).chain_eq

/-- **A prefix of a held chain is held.** -/
theorem held_prefix (hr : st.Reachable acp₀) {X : NodeBlock P ACP} (hX : X ∈ st.tree)
    {d : List (FG.FGBlock P.n)} {D : FG.FGBlock P.n} (h : d ++ [D] <+: (st.σ X.root).chain) :
    ∃ A ∈ st.tree, ∃ C ∈ st.tree, C.parent = some A.root ∧ C.fgView = D ∧ st.Anc C X ∧
      (st.σ A.root).chain = d := by
  obtain ⟨-, -, -, hanc⟩ := accepted_tree P ACP acp₀ _ hr
  have hX' := hanc X hX
  clear hX
  induction hX' with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, hr.σ_genesis] at h
    exact absurd (List.prefix_nil.1 h) (by simp)
  | @tail Y X hY hYX ih =>
    obtain ⟨hYm, hXm, hp⟩ := hYX
    rw [held_chain_step hr hYm hXm hp, List.prefix_concat_iff] at h
    rcases h with h | h
    · obtain ⟨hd, hD⟩ := List.append_inj' h rfl
      exact ⟨Y, hYm, X, hXm, hp, (List.cons.inj hD).1.symm, .refl, hd.symm⟩
    · obtain ⟨A, hA, C, hC, h1, h2, h3, h4⟩ := ih h
      exact ⟨A, hA, C, hC, h1, h2, h3.tail ⟨hYm, hXm, hp⟩, h4⟩

end Consensus.ProtocolBlocks

end
