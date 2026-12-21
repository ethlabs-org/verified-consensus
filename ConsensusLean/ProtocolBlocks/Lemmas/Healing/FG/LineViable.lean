module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum

public section

/-! # A line whose high entries are honestly targeted stays viable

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

end
