module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Finalized
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability

public section

/-! # Viability along a line of blocks

If honest votes name only entries on one line of blocks, the blocks of that line stay viable, also
in an earlier or smaller store. -/

/-! ## A line whose high entries are honestly targeted stays viable

A chain leaves a height `h` only with a quorum of attestations at height `h` naming the entry of
`h`; one of them is in `G` (`Store.CertRows G`: in a run, its signer signed it while honest). If
every attestation in `G` above height `H` names a block compatible with
`P`, then the store's top height is reached through `P`'s line: a block `W ⪯ P` above the
finalized tip at height `≥ H + 1` has a viable descendant, at the top height, or `W` itself at
the top height less one under the justification (`mem_viableTree_of_line`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **Every height a held chain leaves has an attestation in `G` on its entry**, when every
certificate has one: for every `1 ≤ h < σ[X].h`, an ancestor `Z` of `X` has height `h`, and a held
block carries an attestation in `G` of height `h` naming `Z`'s entry. -/
theorem entry_att_of_lt (hr : st.Reachable acp₀) {G : FG.Att P.n → Prop} (hG : st.CertRows G)
    {X : NodeBlock P ACP} (hX : X ∈ st.tree) :
    ∀ h, 1 ≤ h → h < (st.σ X.root).h →
      ∃ Z ∈ st.tree, st.Anc Z X ∧ (st.σ Z.root).h = h ∧
        ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, G a ∧ a.h = h ∧ a.T = (st.σ Z.root).Th :=
  fun _ h1 hlt =>
    let ⟨Z, hZ, hZX, hZh, Y, hY, _, h⟩ := hG.left hr hX h1 hlt
    ⟨Z, hZ, hZX, hZh, Y, hY, h⟩

/-- Ancestry above the finalized tip is ancestry in the FG frame's tree. -/
private theorem frame_anc {B C : NodeBlock P ACP} (hFB : st.Anc st.F B) (hBC : st.Anc B C) :
    st.toFrame.Anc B C := by
  induction hBC with
  | refl => exact .refl
  | @tail Y C hBY hYC ih =>
    exact ih.tail ⟨⟨hYC.1, hFB.trans hBY⟩, ⟨hYC.2.1, (hFB.trans hBY).tail hYC⟩, hYC.2.2⟩

/-- The entry of a height on a held chain names every block of that height below the chain's
top: two ancestors of `X` at the entry's height share its entry. -/
private theorem Th_eq_entry (hr : st.Reachable acp₀) {X Z E : NodeBlock P ACP}
    (hZX : st.Anc Z X) (hEX : st.Anc E X) (hh : (st.σ Z.root).h = (st.σ E.root).h)
    (hET : (st.σ E.root).Th = E.root) : (st.σ Z.root).Th = E.root := by
  rcases Anc.total (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.1 hZX hEX with h | h
  · exact (Healing.Th_eq_of_anc hr h hh.symm).symm.trans hET
  · exact (Healing.Th_eq_of_anc hr h hh).trans hET

/-- **A line whose high entries are honestly targeted stays viable.** Every certificate has an
attestation in `G`. If every attestation in `G` of a held block above height `H` names a block
compatible with `P`, then every `W ⪯ P` above the finalized tip with state height at least `H + 1`
is in the viable tree. -/
theorem mem_viableTree_of_line (hr : st.Reachable acp₀) {G : FG.Att P.n → Prop}
    (hG : st.CertRows G) (H : Nat) {Pb : NodeBlock P ACP}
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, G a → H < a.h →
      ∀ E ∈ st.tree, E.root = a.T → st.Anc E Pb ∨ st.Anc Pb E)
    {W : NodeBlock P ACP} (hW : W ∈ st.tree) (hF : st.Anc st.F W) (hWP : st.Anc W Pb)
    (hh : H + 1 ≤ (st.σ W.root).h) : W ∈ st.toFrame.viableTree st.tree := by
  suffices hs : ∃ W' ∈ st.tree, st.Anc W W' ∧ st.IsViable W' by
    obtain ⟨W', hW', hWW', hv⟩ := hs
    exact ⟨hW, frame_anc .refl hF, W', hW', ⟨hW', hF.trans hWW', hv⟩, frame_anc hF hWW'⟩
  have hcoh := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.1
  obtain ⟨-, hJt, -, ⟨K, hK, hKJ, hKj⟩, -, ⟨X, hX, hXh⟩, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hr
  by_cases hWm : st.hmax ≤ (st.σ W.root).h
  · exact ⟨W, hW, .refl, Or.inl hWm⟩
  push Not at hWm
  -- the honest entry of the height below the top, on the top chain
  obtain ⟨Z, -, hZX, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    entry_att_of_lt hr hG hX (st.hmax - 1) (by omega) (by omega)
  obtain ⟨E, hE, hEX, hEh, hET⟩ :=
    Goldilocks.Store.entry_at_height P ACP hr hX (h := st.hmax - 1) (by omega) (by omega)
  have hZT := Th_eq_entry hr hZX hEX (hZh.trans hEh.symm) hET
  have hXv : st.IsViable X := Or.inl hXh.ge
  rcases hT Y hY a ha haH (by omega) E hE (hZT ▸ haT).symm with hEP | hPE
  · rcases Anc.total hcoh hEP hWP with hEW | hWE
    · -- `W` is at the height below the top, entered at `E`
      have hWh : (st.σ W.root).h + 1 = st.hmax := by
        have := Healing.h_le_of_store_anc hr hEW
        omega
      have hjm := hj_lt_hmax_of_reachable hr
      by_cases hj : st.hj + 1 < st.hmax
      · exact ⟨W, hW, .refl, Or.inr ⟨hWh, Or.inl hj⟩⟩
      obtain ⟨J', hJ', hJr, hJK, hcase⟩ := Goldilocks.Store.J_entry_hj P ACP hr hK
      obtain rfl : J' = st.J := hcoh.1 hJ' hJt (hJr.trans hKJ)
      rcases hcase with ⟨-, h0⟩ | ⟨hJh, hJT⟩
      · omega
      have hKh := hj_lt_h hr hK
      obtain ⟨Z', -, hZK, hZh', Y', hY', a', ha', haH', hah', haT'⟩ :=
        entry_att_of_lt hr hG hK (st.hmax - 1) (by omega) (by omega)
      have hZT' := Th_eq_entry hr hZK hJK (by omega) hJT
      rcases hT Y' hY' a' ha' haH' (by omega) st.J hJt (hZT' ▸ haT').symm with hJP | hPJ
      · have hJW : st.Anc st.J W := by
          rcases Anc.total hcoh hJP hWP with hJW | hWJ
          · exact hJW
          · have h1 := Healing.Th_eq_of_anc hr hWJ (by omega)
            have h2 := Healing.Th_eq_of_anc hr hEW (by omega)
            obtain rfl : st.J = E := hcoh.1 hJt hE (by rw [← hJT, h1, h2, hET])
            exact hEW
        exact ⟨W, hW, .refl, Or.inr ⟨hWh, Or.inr hJW⟩⟩
      · exact ⟨K, hK, hWP.trans (hPJ.trans hJK), Or.inl (by omega)⟩
    · exact ⟨X, hX, hWE.trans hEX, hXv⟩
  · exact ⟨X, hX, hWP.trans (hPE.trans hEX), hXv⟩

/-- **A high justification is honestly attested.** When every certificate has an attestation in `G`
and the store's justified height exceeds `H`, a block of the store carries an attestation in `G`,
above height `H`, naming `Σ.J` (the entry attestation of `Σ.J`'s justifying height). -/
theorem J_honest_att (hr : st.Reachable acp₀) {G : FG.Att P.n → Prop}
    (hG : st.CertRows G) {H : Nat} (hh : H + 1 ≤ st.hj) :
    ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, G a ∧ H < a.h ∧ a.T = st.J.root := by
  have hcoh := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.1
  obtain ⟨-, hJt, -, ⟨K, hK, hKJ, hKj⟩, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
  obtain ⟨J', hJ', hJr, hJK, hcase⟩ := Goldilocks.Store.J_entry_hj P ACP hr hK
  obtain rfl : J' = st.J := hcoh.1 hJ' hJt (hJr.trans hKJ)
  rcases hcase with ⟨-, h0⟩ | ⟨hJh, hJT⟩
  · omega
  have hKh := hj_lt_h hr hK
  obtain ⟨Z, -, hZK, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    entry_att_of_lt hr hG hK st.hj (by omega) (by omega)
  have hZT := Th_eq_entry hr hZK hJK (by omega) hJT
  exact ⟨Y, hY, a, ha, haH, by omega, haT.trans hZT⟩

end Store

end Consensus.ProtocolBlocks

/-! ## A line's top block is itself viable when no block is two slots above it

`mem_viableTree_of_line` gives a block `P` of an honestly targeted line a viable descendant. When
the store holds no block more than one slot above `P`, `P` itself is a viable head: a block
raises the state height by at most one and has a later slot than its parent, so `P`'s line
reaches at most `h(P) + 1`; the top height's entry is honestly targeted, hence on `P`'s line, so
`h_max ≤ h(P) + 1`; and a justification at `h(P)` is honestly targeted, so it is `P`'s own entry
of that height, an ancestor of `P`. Stock Goldilocks needs no status-level viability; ePBS reads a
payload status `⟨P, FULL⟩` only at a viable head `P` without a binding child. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **A line's top block is a viable head.** If every certificate has an attestation in `G`, every
attestation in `G` of a held block above height `H` names a block compatible with `B`, `B` is
held above the finalized tip at state height at least `H + 1`, and no held block is more than one
slot above `B`, then `B` is a viable head of the store's frame. -/
theorem mem_viableHeads_of_line_top (hr : st.Reachable acp₀) {G : FG.Att P.n → Prop}
    (hG : st.CertRows G) (H : Nat) {B : NodeBlock P ACP}
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, G a → H < a.h →
      ∀ E ∈ st.tree, E.root = a.T → st.Anc E B ∨ st.Anc B E)
    (hB : B ∈ st.tree) (hF : st.Anc st.F B) (hh : H + 1 ≤ (st.σ B.root).h)
    (hslot : ∀ Y ∈ st.tree, Y.slot ≤ B.slot + 1) : B ∈ st.toFrame.viableHeads := by
  have hcoh := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.1
  obtain ⟨-, hJt, -, -, -, ⟨X, hX, hXh⟩, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
  -- slots increase strictly along strict ancestry
  have slot_lt : ∀ {A W : NodeBlock P ACP}, st.Anc A W → A ≠ W → A.slot < W.slot := by
    intro A W h hne
    induction h with
    | refl => exact absurd rfl hne
    | @tail Y W' hAY hYW ih =>
      obtain ⟨hY, hW', hp⟩ := hYW
      have hs := hcoh.2 Y hY W' hW' hp
      by_cases hA : A = Y
      · rw [hA]; exact hs
      · exact (ih hA).trans hs
  -- a block raises the state height by at most one
  have h_step : ∀ {Y W : NodeBlock P ACP}, ParentIn st.tree Y W →
      (st.σ W.root).h ≤ (st.σ Y.root).h + 1 := by
    intro Y W hYW
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hYW.2.1 hYW.2.2
    rcases P.fg.stateTransition_ThSlot ht with ⟨e, -, -⟩ | ⟨e, -, -⟩ <;> omega
  -- the top height is at most one above `B`'s
  have hmax : st.hmax ≤ (st.σ B.root).h + 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨Z, -, hZX, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
      entry_att_of_lt hr hG hX (st.hmax - 1) (by omega) (by omega)
    obtain ⟨E, hE, hEX, hEh, hET⟩ :=
      Goldilocks.Store.entry_at_height P ACP hr hX (h := st.hmax - 1) (by omega) (by omega)
    have hZT : (st.σ Z.root).Th = E.root := by
      rcases Anc.total hcoh hZX hEX with h | h
      · exact (Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm).symm).symm.trans hET
      · exact (Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm)).trans hET
    rcases hT Y hY a ha haH (by omega) E hE (hZT ▸ haT).symm with hEB | hBE
    · have := Healing.h_le_of_store_anc hr hEB
      omega
    · rcases hBE.cases_tail with hEB | ⟨Q, hBQ, hQE⟩
      · rw [hEB] at hEh
        omega
      have hQB : Q = B := by
        by_contra hne
        have h1 := slot_lt hBQ (Ne.symm hne)
        have h2 := hcoh.2 Q hQE.1 E hQE.2.1 hQE.2.2
        have h3 := hslot E hE
        omega
      subst hQB
      have hEs := h_step hQE
      have hXE : E ≠ X := by
        rintro rfl
        omega
      have h1 := slot_lt hEX hXE
      have h2 := hcoh.2 Q hQE.1 E hQE.2.1 hQE.2.2
      have h3 := hslot X hX
      omega
  refine ⟨hB, hF, ?_⟩
  by_cases hm : st.hmax ≤ (st.σ B.root).h
  · exact Or.inl hm
  have hjm := hj_lt_hmax_of_reachable hr
  by_cases hj : st.hj + 1 < st.hmax
  · exact Or.inr ⟨by omega, Or.inl hj⟩
  refine Or.inr ⟨by omega, Or.inr ?_⟩
  -- the justification is at `B`'s height, honestly targeted, so `B`'s own entry
  obtain ⟨Y, hY, a, ha, haH, haHa, haT⟩ :=
    J_honest_att hr hG (H := H) (by omega)
  rcases hT Y hY a ha haH haHa st.J hJt haT.symm with hJB | hBJ
  · exact hJB
  obtain ⟨E, hE, hEB, hEh, hET⟩ :=
    Goldilocks.Store.entry_at_height P ACP hr hB (h := (st.σ B.root).h) (by omega) le_rfl
  rcases J_self_entry hr with ⟨-, h0⟩ | ⟨hJh, hJT⟩
  · omega
  have h1 := Healing.Th_eq_of_anc hr hBJ (by omega)
  have h2 := Healing.Th_eq_of_anc hr hEB hEh.symm
  obtain rfl : st.J = E := hcoh.1 hJt hE (by rw [← hJT, h1, h2, hET])
  exact hEB

end Consensus.ProtocolBlocks

/-! ## Viability passes back along a relay when honest targets agree

Two FG stores `st₁` (earlier) and `st₂` (later) over one coherent universe. Each certificate of
either store has a good row (`CertRows`), such as a row signed while its signer was honest. Every
block of `st₁` above `st₂`'s finalized tip is relayed into `st₂`, and the blocks named by good rows
of either store above a height `H` ("honestly targeted") are compatible with each other and with
`st₂`'s finalized tip. Then a block of `st₁`'s frame above height `H` that is a viable head of `st₂`
is a viable head of `st₁` (`isViable_of_relay_targets`). A block of height `H` need not be: the
stores may justify different blocks at height `H`, where nothing is said about the rows. This
replaces FG safety (quorum intersection) by agreement of honest targets, for every quorum rule:

* `st₂`'s top height is at least `st₁`'s: the entry of the height below `st₁`'s top is honestly
  targeted, so compatible with `st₂`'s finalized tip; above it, the top block is relayed; below it,
  the finalized tip is a self entry of a higher height.
* At equal top heights `h + 1` with `st₁`'s justified height `h`, `st₁`'s justification is
  honestly targeted; it is relayed (with the block justifying it) or below `st₂`'s finalized tip,
  so `st₂`'s justified height is `h` too, and two compatible self entries of one height coincide. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- A held block below the genesis block is the genesis block. -/
private theorem eq_genesis_of_anc {U : Set (NodeBlock P ACP)} {E : NodeBlock P ACP}
    (h : Goldilocks.Anc U E (P.genesisBlock acp₀)) : E = P.genesisBlock acp₀ := by
  rcases h.cases_tail with he | ⟨Z, -, hZ⟩
  · exact he.symm
  · exact absurd hZ.2.2 (by simp [Params.genesisBlock])

/-- A block below a held block is held, with store ancestry. -/
private theorem mem_of_anc_universe {st : Store P ACP} (hr : st.Reachable acp₀)
    {U : Set (NodeBlock P ACP)} (hU : Coherent U) (hsub : st.tree ⊆ U) {Z W : NodeBlock P ACP}
    (h : Goldilocks.Anc U Z W) (hW : W ∈ st.tree) : Z ∈ st.tree ∧ st.Anc Z W := by
  have h' := anc_of_anc_universe hr hU hsub h hW
  by_cases hZW : Z = W
  · exact ⟨hZW ▸ hW, h'⟩
  · exact ⟨(h'.mem hZW).1, h'⟩

/-- The justification is the genesis block, or a self entry of the justified height, named by a good
row above every lower height. -/
private theorem J_cases {st : Store P ACP} (hr : st.Reachable acp₀)
    {Good : FG.Att P.n → Prop} (hC : st.CertRows Good) :
    st.J = P.genesisBlock acp₀ ∨ ((st.σ st.J.root).h = st.hj ∧
      (st.σ st.J.root).Th = st.J.root ∧
      ∀ {H}, H < st.hj → ∃ a, Good a ∧ H < a.h ∧ a.T = st.J.root) := by
  obtain ⟨-, hJ, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
  rcases J_self_entry hr with ⟨hg, -⟩ | ⟨hh, hT⟩
  · exact Or.inl hg
  · refine Or.inr ⟨hh, hT, fun h => ?_⟩
    obtain ⟨-, -, a, -, haH, hah, haT⟩ := J_honest_att hr hC h
    exact ⟨a, haH, hah, haT⟩

/-- **Viability of a shared block passes from a later store to an earlier one** when the earlier
store's blocks above the later finalized tip are relayed and honest targets above a height that the
block exceeds agree. -/
theorem isViable_of_relay_targets {st₁ st₂ : Store P ACP}
    (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U)
    {Good : FG.Att P.n → Prop} (hC₁ : st₁.CertRows Good) (hC₂ : st₂.CertRows Good)
    {H : Nat} (hFc : ∀ E ∈ st₁.tree, (∃ a, Good a ∧ H < a.h ∧ a.T = E.root) →
      Goldilocks.Compatible U E st₂.F)
    (hpair : ∀ E₁ ∈ st₁.tree, ∀ E₂ ∈ st₂.tree, (∃ a, Good a ∧ H < a.h ∧ a.T = E₁.root) →
      (∃ a, Good a ∧ H < a.h ∧ a.T = E₂.root) → Goldilocks.Compatible U E₁ E₂)
    (hrelay : ∀ Z ∈ st₁.tree, Goldilocks.Anc U st₂.F Z → Z ∈ st₂.tree)
    {X : NodeBlock P ACP} (hX : X ∈ st₁.toFrame.tree) (hXH : H < (st₁.σ X.root).h)
    (hXv : X ∈ st₂.toFrame.viableHeads) :
    X ∈ st₁.toFrame.viableHeads := by
  rw [Store.toFrame_tree] at hX
  rw [Store.toFrame_viableHeads] at hXv ⊢
  obtain ⟨hX₁, hFX⟩ := hX
  obtain ⟨hX₂, -, hv⟩ := hXv
  let G := P.genesisBlock acp₀
  have hσ {Y : NodeBlock P ACP} (h₁ : Y ∈ st₁.tree) (h₂ : Y ∈ st₂.tree) :
      st₁.σ Y.root = st₂.σ Y.root := σ_eq_of_mem hR₁ hR₂ hU.1 hsub₁ hsub₂ h₁ h₂
  obtain ⟨hF₂, hJ₂, hFJ₂, -, hge₂, -, ⟨BF, hBF, hBFF⟩⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hR₂
  obtain ⟨-, hJ₁, -, ⟨Bj, hBj, hBjJ, hBjhj⟩, -, ⟨Z, hZ, hZh⟩, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hR₁
  have hjm₁ := hj_lt_hmax_of_reachable hR₁
  have hjm₂ := hj_lt_hmax_of_reachable hR₂
  have hXm := hge₂ X hX₂
  rw [← hσ hX₁ hX₂] at hXm
  have hG₂ : G ∈ st₂.tree := genesis_mem hR₂
  -- `st₂`'s finalized tip is genesis or a self entry
  have hFself : st₂.F = G ∨ (st₂.σ st₂.F.root).Th = st₂.F.root := by
    rcases fin_pair_self_entry hR₂ hBF with ⟨hg, -⟩ | ⟨W, hW, hWr, -, hWT⟩
    · left
      exact (Goldilocks.Store.accepted_tree _ _ _ _ hR₂).2.1.1 hF₂ hG₂ (hBFF.symm.trans hg)
    · obtain rfl : W = st₂.F := (Goldilocks.Store.accepted_tree _ _ _ _ hR₂).2.1.1 hW hF₂
        (hWr.trans hBFF)
      exact Or.inr hWT
  -- the top height of `st₂` is at least `st₁`'s
  have hM : st₁.hmax ≤ st₂.hmax := by
    by_contra hlt
    push Not at hlt
    rw [← hZh] at hlt
    have hZ2 : 2 ≤ (st₁.σ Z.root).h := by omega
    obtain ⟨Zb, hZb, hZbZ, hZbh, -, -, a, -, haH, hah, haT⟩ :=
      entry_att_of_lt hR₁ hC₁ hZ ((st₁.σ Z.root).h - 1) (by omega) (by omega)
    obtain ⟨⟨E, hE, hEr, hEZb, hEh, hET⟩, -⟩ :=
      Goldilocks.Store.entry_state_of_source _ _ _ _ hR₁ Zb hZb
    have hETs : (st₁.σ E.root).Th = E.root := hET.trans hEr.symm
    by_cases hFE : Goldilocks.Anc U st₂.F E
    · have hZ₂ := hrelay Z hZ (hFE.trans (Goldilocks.Anc.mono hsub₁ (hEZb.trans hZbZ)))
      have := hge₂ Z hZ₂
      rw [← hσ hZ hZ₂] at this
      omega
    · rcases hFc E hE ⟨a, haH, by omega, haT.trans hEr.symm⟩ with h | h
      swap
      · exact hFE h
      obtain ⟨hE₂, hEF⟩ := mem_of_anc_universe hR₂ hU hsub₂ h hF₂
      have hEh₂ : (st₂.σ E.root).h = (st₁.σ Z.root).h - 1 := by
        rw [← hσ hE hE₂, hEh, hZbh]
      have hle := Healing.h_le_of_store_anc hR₂ hEF
      have hFh := hge₂ _ hF₂
      have hTh := Healing.Th_eq_of_anc hR₂ hEF (by omega)
      rw [← hσ hE hE₂, hETs] at hTh
      rcases hFself with hg | hT
      · rw [hg] at hFE h
        have hEG := eq_genesis_of_anc h
        rw [hEG] at hFE
        exact hFE .refl
      · obtain rfl : E = st₂.F := hU.1 (hsub₂ hE₂) (hsub₂ hF₂) (hTh.symm.trans hT)
        exact hFE .refl
  -- viability at `st₁`
  refine ⟨hX₁, hFX, ?_⟩
  rw [Store.isViable_iff] at hv ⊢
  rw [← hσ hX₁ hX₂] at hv
  have hXh1 := hj_lt_h hR₁ hX₁
  by_cases hm : st₁.hmax ≤ (st₁.σ X.root).h
  · exact Or.inl hm
  have hmeq : st₁.hmax = st₂.hmax := by omega
  refine Or.inr ⟨by omega, ?_⟩
  by_cases hj : st₁.hj + 1 < st₁.hmax
  · exact Or.inl hj
  right
  set h := (st₁.σ X.root).h with hhdef
  have hj₁ : st₁.hj = h := by omega
  rcases J_cases hR₁ hC₁ with hg₁ | ⟨hJ₁h, hJ₁T, hJ₁a⟩
  · rw [hg₁]
    exact (Goldilocks.Store.accepted_tree _ _ _ _ hR₁).2.2.2 X hX₁
  -- `st₁`'s justification is genesis, or in `st₂` with `st₂`'s justified height `h`
  have key : st₁.J = G ∨ (st₁.J ∈ st₂.tree ∧ st₂.hj = h) := by
    rcases hFc st₁.J hJ₁ (hJ₁a (by omega)) with h' | h'
    · obtain ⟨hJ₁₂, hJF⟩ := mem_of_anc_universe hR₂ hU hsub₂ h' hF₂
      rcases J_self_entry hR₂ with ⟨hg₂, -⟩ | ⟨hJ₂h, -⟩
      · rw [hg₂] at hFJ₂
        have hFG := eq_genesis_of_anc (Goldilocks.Anc.mono hsub₂ hFJ₂)
        rw [hFG] at h'
        exact Or.inl (eq_genesis_of_anc h')
      · have hle := Healing.h_le_of_store_anc hR₂ (hJF.trans hFJ₂)
        rw [← hσ hJ₁ hJ₁₂, hJ₁h] at hle
        exact Or.inr ⟨hJ₁₂, by omega⟩
    · obtain ⟨E', hE', hE'r, hE'B, -⟩ := J_entry_of_reachable hR₁ hBj
      obtain rfl : E' = st₁.J := (Goldilocks.Store.accepted_tree _ _ _ _ hR₁).2.1.1 hE' hJ₁
        (hE'r.trans hBjJ)
      have hBj₂ := hrelay Bj hBj (h'.trans (Goldilocks.Anc.mono hsub₁ hE'B))
      obtain ⟨hJ₁₂, -⟩ := mem_of_anc_universe hR₂ hU hsub₂ (Goldilocks.Anc.mono hsub₁ hE'B) hBj₂
      have hmx := (jMax_iff st₂).mp (jMax_of_reachable hR₂) Bj hBj₂ st₁.J hJ₁₂
        (by rw [← hσ hBj hBj₂, hBjJ]) (anc_of_anc_universe hR₂ hU hsub₂ h' hJ₁₂)
      rw [← hσ hBj hBj₂, hBjhj] at hmx
      exact Or.inr ⟨hJ₁₂, by omega⟩
  rcases key with hg₁ | ⟨hJ₁₂, hj₂⟩
  · rw [hg₁]
    exact (Goldilocks.Store.accepted_tree _ _ _ _ hR₁).2.2.2 X hX₁
  -- `st₂`'s justification is `st₁`'s: two compatible self entries of height `h`
  have hJeq : st₁.J = st₂.J := by
    obtain ⟨-, -, a₂, -, haH₂, hah₂, haT₂⟩ := J_honest_att hR₂ hC₂ (H := H) (by omega)
    have hJ₂T : (st₂.σ st₂.J.root).h = h ∧ (st₂.σ st₂.J.root).Th = st₂.J.root := by
      rcases J_self_entry hR₂ with ⟨-, h0⟩ | ⟨hh0, hT0⟩
      · omega
      · exact ⟨hh0.trans hj₂, hT0⟩
    have hJ₁₂h : (st₂.σ st₁.J.root).h = h := by rw [← hσ hJ₁ hJ₁₂, hJ₁h, hj₁]
    have hJ₁₂T : (st₂.σ st₁.J.root).Th = st₁.J.root := by rw [← hσ hJ₁ hJ₁₂, hJ₁T]
    rcases hpair st₁.J hJ₁ st₂.J hJ₂ (hJ₁a (by omega)) ⟨a₂, haH₂, hah₂, haT₂⟩ with h' | h'
    · have hT := Healing.Th_eq_of_anc hR₂ (anc_of_anc_universe hR₂ hU hsub₂ h' hJ₂)
        (by rw [hJ₂T.1, hJ₁₂h])
      rw [hJ₂T.2, hJ₁₂T] at hT
      exact hU.1 (hsub₁ hJ₁) (hsub₂ hJ₂) hT.symm
    · have hT := Healing.Th_eq_of_anc hR₂ (anc_of_anc_universe hR₂ hU hsub₂ h' hJ₁₂)
        (by rw [hJ₂T.1, hJ₁₂h])
      rw [hJ₂T.2, hJ₁₂T] at hT
      exact hU.1 (hsub₁ hJ₁) (hsub₂ hJ₂) hT
  rcases hv with hv | ⟨-, hv | hv⟩
  · omega
  · omega
  · rw [hJeq]
    exact anc_of_anc_universe hR₁ hU hsub₁ (Goldilocks.Anc.mono hsub₂ hv) hX₁

end Consensus.ProtocolBlocks

/-! ## Certificate facts of a smaller store

The rows and the agreement of certificates pass to a smaller store
(`CertRows.of_subset`, `CertsAgreeWith.of_subset`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st st' st₁ st₂ : Store P ACP}

/-- A block of the smaller store has the same state in both. -/
private theorem σ_sub (hR : st.Reachable acp₀) (hR' : st'.Reachable acp₀) (h : st.tree ⊆ st'.tree)
    {X : NodeBlock P ACP} (hX : X ∈ st.tree) : st.σ X.root = st'.σ X.root :=
  σ_eq_of_mem hR hR' (Store.accepted_tree _ _ _ _ hR').2.1.1 h subset_rfl hX (h hX)

/-- The rows of a store are rows of every smaller store of the same run. -/
theorem _root_.Consensus.Goldilocks.Store.CertRows.of_subset {G : FG.Att P.n → Prop}
    (hG : st'.CertRows G) (hR : st.Reachable acp₀) (hR' : st'.Reachable acp₀)
    (h : st.tree ⊆ st'.tree) : st.CertRows G := by
  intro W hW d D S R hd hQ hS
  rw [σ_sub hR hR' h hW] at hd
  obtain ⟨Z, hZ, hZW, a, ha, hRa, hGa⟩ := hG (h hW) hd hQ hS
  have hZW' := anc_of_anc_universe hR (Store.accepted_tree _ _ _ _ hR').2.1 h hZW hW
  refine ⟨Z, ?_, hZW', a, ha, hRa, hGa⟩
  by_cases e : Z = W
  · exact e ▸ hW
  · exact (Anc.mem hZW' e).1

/-- The certificates of smaller stores agree too. -/
theorem _root_.Consensus.Goldilocks.Store.CertsAgreeWith.of_subset (hA : st₁.CertsAgreeWith st₂)
    (hR : st.Reachable acp₀) (hR' : st'.Reachable acp₀) (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) (h : st.tree ⊆ st₁.tree) (h' : st'.tree ⊆ st₂.tree) :
    st.CertsAgreeWith st' where
  final hX hW hc hd := hA.final (h hX) (h' hW) (σ_sub hR hR₁ h hX ▸ hc) (σ_sub hR' hR₂ h' hW ▸ hd)
  justified hX hW hc hd :=
    hA.justified (h hX) (h' hW) (σ_sub hR hR₁ h hX ▸ hc) (σ_sub hR' hR₂ h' hW ▸ hd)

end Consensus.ProtocolBlocks

end
