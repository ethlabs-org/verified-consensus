module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/Retention/Prefix.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

/-- **The entry of every height of a chain**: for a held `C` and `1 ≤ h ≤ σ[C].h`, an ancestor of
`C` has state height `h` and is its own entry. -/
theorem entry_at_height {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {C : NodeBlock P ACP} (hC : C ∈ st.tree) {h : Nat} (h1 : 1 ≤ h)
    (hle : h ≤ (st.σ C.root).h) :
    ∃ Z ∈ st.tree, st.Anc Z C ∧ (st.σ Z.root).h = h ∧ (st.σ Z.root).Th = Z.root :=
  Goldilocks.Store.entry_at_height P ACP hr hC h1 hle

/-- **A chain that left an entry carries an attestation in `G` naming it** (G0.2 (f)), when every
certificate has one. -/
theorem honest_att_of_left {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {G : FG.Att P.n → Prop} (hG : st.CertRows G)
    {E C : NodeBlock P ACP} (hET : (st.σ E.root).Th = E.root) (hEC : st.Anc E C)
    (hlt : (st.σ E.root).h < (st.σ C.root).h) :
    ∃ W ∈ st.tree, ∃ att ∈ W.fgPayload, att.T = E.root ∧ G att :=
  have hne : E ≠ C := by rintro rfl; exact lt_irrefl _ hlt
  have ⟨hE, hC⟩ := Anc.mem hEC hne
  let ⟨W, hW, _, a, ha, ⟨_, haT⟩, hGa⟩ := hG.left_row hr hE hC hEC hlt
  ⟨W, hW, a, ha, haT.trans hET, hGa⟩

end Consensus.ProtocolBlocks

end
