module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache

public section

/-! # A finalized block and a high block of another store

`finalized_comparable_of_rows`: the finalized block of one store is on the line of a block above
the height `H` in another, if every attestation above `H` that names the justified block is on that
line.
The rows and the agreement of certificates pass to a smaller store
(`CertRows.of_subset`, `CertsAgreeWith.of_subset`). -/

namespace Consensus.ProtocolBlocks
open Consensus.Goldilocks

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st st' st₁ st₂ : Store P ACP}
  {U : Set (NodeBlock P ACP)}

/-- **The finalized block of `st` is comparable with a block `B` of `st'` above the height `H`.**
The certificates of `st` have rows in `G`; those of the two stores agree; and a row in `G` above `H`
that names the justified block of `st` puts that block on the line of `B`. -/
theorem finalized_comparable_of_rows (hU : Coherent U) (hR : st.Reachable acp₀)
    (hR' : st'.Reachable acp₀) (hsub : st.tree ⊆ U) (hsub' : st'.tree ⊆ U) {G : FG.Att P.n → Prop}
    (hG : st.CertRows G) (hA : st.CertsAgreeWith st') {B : NodeBlock P ACP} (hB : B ∈ st'.tree)
    {H : Nat} (hH : H < (st'.σ B.root).h)
    (line : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, G a → H < a.h → a.T = st.J.root →
      Anc U st.J B ∨ Anc U B st.J) : Anc U st.F B ∨ Anc U B st.F := by
  by_cases h : H + 1 ≤ st.hj
  · obtain ⟨Y, hY, a, ha, hGa, hah, haT⟩ := J_honest_att hR hG h
    have hFJ := (Store.cache_invariants _ _ _ _ hR).2.2.1.mono hsub
    exact (line Y hY a ha hGa hah haT).elim (fun h => Or.inl (hFJ.trans h)) (Anc.total hU hFJ)
  · exact Or.inl ((F_anc_of_hj_lt_of_safe hR hR' hU hsub hsub' hA hB (by omega)).mono hsub')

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
