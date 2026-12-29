module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Certificates
public import Mathlib.Data.Set.Card
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Accountable
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants

public section

/-! # Certificates in a store

The quorums behind the held states, for any quorum rule. If the certificates of two stores agree,
so do their finalized blocks. -/

/-! ## Certificates on held chains, for any quorum rule

The chain that a held block's state records is made of held blocks: a prefix of it is the chain of a
held ancestor. So a certificate on the chain of a held block has a held parent, whose state its test
read. The kernels below take what they need from the rule as `Store.CertRows` and
`Store.CertsAgreeWith`; `certRows_of_card` and `certsAgreeWith_of_safe` give both for the stock
rule. -/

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

/-- A root on the chain that a held block's state records is that of a held block below it. -/
theorem held_root (hr : st.Reachable acp₀) {B : NodeBlock P ACP} (hB : B ∈ st.tree) {r : Nat}
    (h : r ∈ P.fg.roots (st.σ B.root).chain) : ∃ Y ∈ st.tree, st.Anc Y B ∧ Y.root = r := by
  obtain ⟨c, hc, hmem, -⟩ := held_chain hr hB
  rw [(P.fg.certified hc).chain_eq] at h
  obtain ⟨Y, hY, rfl⟩ : ∃ Y ∈ P.genesisBlock acp₀ :: c, Y.root = r := by
    simpa [FG.FGParams.roots, Block.fgView, Params.fg, Params.genesisBlock, eq_comm] using h
  exact ⟨Y, (hmem Y hY).1, (hmem Y hY).2, rfl⟩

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

/-- An attestation on the chain up to a certificate's block is in a held block below. -/
theorem held_prefixAtts (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree)
    {c : List (FG.FGBlock P.n)} (hc : c <+: (st.σ W.root).chain) {a : FG.Att P.n}
    (ha : a ∈ P.fg.chainAtts c) : ∃ Y ∈ st.tree, st.Anc Y W ∧ a ∈ Y.fgPayload :=
  held_chainAtts hr hW ((hc.sublist.flatMap _).subset ha)

/-! ## A certificate with a good row -/

theorem _root_.Consensus.Goldilocks.Store.CertRows.mono {G G' : FG.Att P.n → Prop}
    (hG : st.CertRows G) (h : ∀ Z ∈ st.tree, ∀ a ∈ Z.fgPayload, G a → G' a) : st.CertRows G' :=
  fun _ hW _ _ _ _ hd hS hv =>
    let ⟨Z, hZ, hZW, a, ha, hR, hGa⟩ := hG hW hd hS hv
    ⟨Z, hZ, hZW, a, ha, hR, h Z hZ a ha hGa⟩

/-! ## Two certificates of one height -/

variable {st₁ st₂ : Store P ACP}

/-- **G1.2 at the stores.** A block `F` finalized by the state of a held `X` of `st₁` is a store
ancestor of every held `W` of `st₂` whose state height exceeds the finalized height, when the
certificates of the two stores agree: `W`'s chain left the finalized height at the block that `X`
finalizes (roots are injective on the coherent `U`). -/
theorem finalized_anc_of_safe {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) (hA : st₁.CertsAgreeWith st₂)
    {X F W : NodeBlock P ACP} (hX : X ∈ st₁.tree) (hF : F ∈ st₁.tree)
    (hFr : F.root = (st₁.σ X.root).F) (hW : W ∈ st₂.tree)
    (hlt : (st₁.σ X.root).hF < (st₂.σ W.root).h) : st₂.Anc F W := by
  obtain ⟨hc, hC⟩ := held_certified hR₁ hX
  have hC' := (held_certified hR₂ hW).2
  have hroot : (st₁.σ X.root).F ∈ P.fg.roots (st₂.σ W.root).chain := by
    rcases Nat.eq_zero_or_pos (st₁.σ X.root).hF with h0 | h0
    · rw [(FG.chain_invariants _ _ _ hc).2.2.2.2.1 h0]; exact List.mem_cons_self
    · obtain ⟨d, D, S, hd, hS, -⟩ := hC.final h0
      obtain ⟨d', D', x, S', hd', hS', hx, -⟩ := hC'.leaves _ h0 hlt
      exact hA.final hX hW hd hd' hS hS' ▸ hx
  obtain ⟨Y, hY, hYW, hYr⟩ := held_root hR₂ hW hroot
  exact hU.1 (hsub₂ hY) (hsub₁ hF) (hYr.trans hFr.symm) ▸ hYW

/-- **Finalized tips are compatible** (G1.4 at the stores): a block finalized by a held `B` of one
store and the finalized tip of another, when the certificates of the two stores agree both ways. -/
theorem finalized_compatible {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) (hA : st₁.CertsAgreeWith st₂)
    (hA' : st₂.CertsAgreeWith st₁) {B X : NodeBlock P ACP} (hB : B ∈ st₁.tree) (hX : X ∈ st₁.tree)
    (hXr : X.root = (st₁.σ B.root).F) : Goldilocks.Compatible U X st₂.F := by
  obtain ⟨hF, -, -, -, -, -, C, hC, hCF⟩ := cache_invariants _ _ _ _ hR₂
  have below : ∀ {st : Store P ACP}, st.Reachable acp₀ → st.tree ⊆ U → ∀ {W Y : NodeBlock P ACP},
      W ∈ st.tree → Y ∈ st.tree → Y.root = (st.σ W.root).F → Goldilocks.Anc U Y W := by
    intro st hR hsub W Y hW hY hYr
    obtain ⟨-, ⟨Y', hY', hYr', hYW⟩, -⟩ := entry_state_of_source P ACP acp₀ _ hR W hW
    exact hU.1 (hsub hY') (hsub hY) (hYr'.trans hYr.symm) ▸ hYW.mono hsub
  have hB₁ := FG.chain_invariants _ _ _ (held_certified hR₁ hB).1
  have hC₂ := FG.chain_invariants _ _ _ (held_certified hR₂ hC).1
  have h1 := hB₁.2.1; have h2 := hB₁.2.2.1; have h3 := hC₂.2.1; have h4 := hC₂.2.2.1
  rcases le_total (st₁.σ B.root).hF (st₂.σ C.root).hF with h | h
  · exact Goldilocks.Anc.total hU ((finalized_anc_of_safe hR₁ hR₂ hU hsub₁ hsub₂ hA hB hX hXr hC
      (by omega)).mono hsub₂) (below hR₂ hsub₂ hC hF hCF.symm)
  · exact Goldilocks.Anc.total hU (below hR₁ hsub₁ hB hX hXr) ((finalized_anc_of_safe hR₂ hR₁ hU
      hsub₂ hsub₁ hA' hC hF hCF.symm hB (by omega)).mono hsub₁)

/-- Stock: the certificates of two stores agree when fewer than `2q − n` validators are outside a
set `V` whose attestations on held blocks are never slashable. -/
theorem certsAgreeWith_of_safe [P.fg.StockRule] (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {V : Set (Fin P.n)} (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    (hsafe : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) → (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) →
      a.val ∈ V → ¬ FG.slashable a b) : st₁.CertsAgreeWith st₂ := by
  have key : ∀ {X W c B d D S T}, X ∈ st₁.tree → W ∈ st₂.tree →
      c ++ [B] <+: (st₁.σ X.root).chain → d ++ [D] <+: (st₂.σ W.root).chain →
      P.fg.quorum.On c S → P.fg.quorum.On d T →
      ¬ ∀ v ∈ S ∩ T, ∃ a ∈ P.fg.chainAtts (c ++ [B]), ∃ b ∈ P.fg.chainAtts (d ++ [D]),
        a.val = v ∧ FG.slashable a b := by
    intro X W c B d D S T hX hW hc hd hS hT hw
    have hcard := (FG.quorum_intersection P.fg S T (P.fg.on_iff.1 hS) (P.fg.on_iff.1 hT)).1
    obtain ⟨v, hv, hvV⟩ : ∃ v ∈ S ∩ T, v ∈ V := by
      by_contra! h
      have := Set.ncard_le_ncard (s := ((S ∩ T : Finset (Fin P.n)) : Set (Fin P.n))) (t := Vᶜ) h
      rw [Set.ncard_coe_finset] at this
      exact absurd (hcard.trans this) (not_le.2 hV)
    obtain ⟨a, ha, b, hb, rfl, hab⟩ := hw v hv
    obtain ⟨Y, hY, -, haY⟩ := held_prefixAtts hR₁ hX hc ha
    obtain ⟨Y', hY', -, hbY⟩ := held_prefixAtts hR₂ hW hd hb
    exact hsafe a b ⟨Y, hY, haY⟩ ⟨Y', hY', hbY⟩ hvV hab
  refine ⟨fun hX hW hc hd hS hT => ?_, fun hX hW hc hd hS hT => ?_⟩ <;> by_contra hne
  · refine key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 ?_ (hS.slashable_of_leavesBy hT hne)
    rcases hT with ⟨_, _, _, _, hQ, _⟩ | ⟨_, _, _, _, hQ, _⟩ <;> exact hQ
  · exact key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 hT.choose_spec.choose_spec.2.2.1
      (hS.slashable_of_justifiesBy hT hne)

end Consensus.ProtocolBlocks

/-! ## Few slashable validators give agreeing certificates

Two certificates of one height that name different blocks share at least a third of the validators,
and each of these has a slashable pair of finality votes on the two chains. So while fewer than a
third have such a pair in two stores, the certificates of the stores agree. Nothing is said about
how many validators are faulty. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- **Stock: the certificates of two stores agree while fewer than a third of the validators have a
slashable pair of finality votes in them.** -/
theorem certsAgreeWith_of_convicted [P.fg.StockRule] {st₁ st₂ : Store P ACP}
    (h₁ : st₁.Reachable acp₀) (h₂ : st₂.Reachable acp₀)
    (hcv : ∀ W : Finset (Fin P.n), (∀ v ∈ W,
      ∃ a, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) ∧ ∃ e, (∃ Y ∈ st₂.tree, e ∈ Y.fgPayload) ∧
        a.val = v ∧ FG.slashable a e) → 3 * W.card < P.n) : st₁.CertsAgreeWith st₂ := by
  have key : ∀ {X W c B d D} {S T : Finset (Fin P.n)}, X ∈ st₁.tree → W ∈ st₂.tree →
      c ++ [B] <+: (st₁.σ X.root).chain → d ++ [D] <+: (st₂.σ W.root).chain →
      P.fg.quorum.On c S → P.fg.quorum.On d T →
      ¬ ∀ v ∈ S ∩ T, ∃ a ∈ P.fg.chainAtts (c ++ [B]), ∃ e ∈ P.fg.chainAtts (d ++ [D]),
        a.val = v ∧ FG.slashable a e := by
    intro X W c B d D S T hX hW hc hd hS hT hs
    have h3 : 3 * (S ∩ T).card < P.n := by
      refine hcv _ fun v hv => ?_
      obtain ⟨a, ha, e, he, hav, hsl⟩ := hs v hv
      obtain ⟨Y, hY, -, haY⟩ := held_chainAtts h₁ hX ((hc.sublist.flatMap _).subset ha)
      obtain ⟨Z, hZ, -, heZ⟩ := held_chainAtts h₂ hW ((hd.sublist.flatMap _).subset he)
      exact ⟨a, ⟨Y, hY, haY⟩, e, ⟨Z, hZ, heZ⟩, hav, hsl⟩
    have h2 : 2 * P.fg.q - P.n ≤ (S ∩ T).card :=
      (FG.quorum_intersection P.fg S T (P.fg.on_iff.1 hS) (P.fg.on_iff.1 hT)).1
    have hq : P.fg.q = (2 * P.n + 2) / 3 := rfl
    have hn := P.hn
    omega
  constructor
  · intro X W c B d D j x x' S T hX hW hc hd hS hT
    by_contra hne
    have hT' : P.fg.quorum.On d T := by
      rcases hT with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> exact h
    exact key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 hT' (hS.slashable_of_leavesBy hT hne)
  · intro X W c B d D j x x' S T hX hW hc hd hS hT
    by_contra hne
    exact key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 hT.choose_spec.choose_spec.2.2.1
      (hS.slashable_of_justifiesBy hT hne)

end Consensus.ProtocolBlocks

/-! ## The justification of a held block names an entry of its chain (G0.2 (h)) -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

/-- Two self-entries at the same height below one held carrier are the same block. -/
theorem self_entries_eq {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {X J Y : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hJ : J ∈ st.tree) (hXY : st.Anc X Y) (hJY : st.Anc J Y)
    (hh : (st.σ X.root).h = (st.σ J.root).h)
    (hXT : (st.σ X.root).Th = X.root) (hJT : (st.σ J.root).Th = J.root) : X = J := by
  have hcoh := (Goldilocks.Store.accepted_tree P ACP acp₀ st hr).2.1
  apply hcoh.1 hX hJ
  rcases Anc.total hcoh hXY hJY with h | h
  · exact hXT.symm.trans ((Goldilocks.Healing.Th_eq_of_anc hr h hh.symm).symm.trans hJT)
  · exact hXT.symm.trans ((Goldilocks.Healing.Th_eq_of_anc hr h hh).trans hJT)

end Consensus.ProtocolBlocks

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- The stock finalized pair is the initial pair or has a held self-entry witness. -/
theorem fin_pair_self_entry (hr : st.Reachable acp₀) {X : NodeBlock P ACP}
    (hX : X ∈ st.tree) :
    ((st.σ X.root).F = P.genesisRoot ∧ (st.σ X.root).hF = 0) ∨ ∃ W ∈ st.tree,
      W.root = (st.σ X.root).F ∧ (st.σ W.root).h = (st.σ X.root).hF ∧
      (st.σ W.root).Th = W.root := by
  obtain ⟨hc, hC⟩ := held_certified hr hX
  rcases Nat.eq_zero_or_pos (st.σ X.root).hF with h0 | h0
  · exact .inl ⟨(FG.chain_invariants P.fg _ _ hc).2.2.2.2.1 h0, h0⟩
  · obtain ⟨d, D, S, hd, ⟨τ, _, hτ, _, _, eh, eT, _⟩, _⟩ := hC.final_justified h0
    obtain ⟨A, hA, _, _, _, _, _, rfl⟩ := held_prefix hr hX hd
    obtain rfl := Option.some.inj ((held_certified hr hA).1.symm.trans hτ)
    obtain ⟨⟨E, hE, hEr, _, hEh, hET⟩, _⟩ :=
      Goldilocks.Store.entry_state_of_source P ACP acp₀ _ hr _ hA
    exact .inr ⟨E, hE, hEr.trans eT, hEh.trans eh, hET.trans hEr.symm⟩

end Consensus.ProtocolBlocks

end
