module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants

public section

/-! # Honest nodes agree on what is final while certificates agree

For any quorum rule. `final_compatible_of`: the finalized chains of two stores are prefixes of one
another, if a finality count on one never disagrees with a crossing on the other.
`CertsAgree.final_compatible`: so it is for two nodes that are honest at times up to `b`. -/

namespace Consensus.Goldilocks
open Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st st' : Store P ACP}

private theorem anc_prefix (hr : st.Reachable acp₀) {X Y : NodeBlock P ACP} (h : st.Anc X Y) :
    (st.σ X.root).chain <+: (st.σ Y.root).chain := by
  induction h with
  | refl => exact List.prefix_rfl
  | tail _ h ih =>
    rw [ProtocolBlocks.held_chain_step hr h.1 h.2.1 h.2.2]
    exact ih.trans (List.prefix_append _ _)

/-- A finality count on a chain of `st` agrees with a crossing on a chain of `st'`. -/
def FinalCross (st st' : Store P ACP) : Prop :=
  ∀ {X W : NodeBlock P ACP}, X ∈ st.tree → W ∈ st'.tree → ∀ {c d B D j x x' S T},
    c ++ [B] <+: (st.σ X.root).chain → d ++ [D] <+: (st'.σ W.root).chain →
      P.fg.FinalizesBy c B j x S → P.fg.LeavesBy d D j x' T → x = x'

theorem finalCross_iff : FinalCross st st' ↔
    ∀ {X W : NodeBlock P ACP}, X ∈ st.tree → W ∈ st'.tree → ∀ {c d B D j x x' S T},
      c ++ [B] <+: (st.σ X.root).chain → d ++ [D] <+: (st'.σ W.root).chain →
        P.fg.FinalizesBy c B j x S → P.fg.LeavesBy d D j x' T → x = x' := Iff.rfl

/-- A block that `X` finalizes is below every block of the other store of a greater height. -/
private theorem finalized_anc {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hR : st.Reachable acp₀) (hR' : st'.Reachable acp₀) (hsub : st.tree ⊆ U) (hsub' : st'.tree ⊆ U)
    (h : FinalCross st st') {X F W : NodeBlock P ACP} (hX : X ∈ st.tree) (hW : W ∈ st'.tree)
    (hF : F ∈ st.tree) (hFr : F.root = (st.σ X.root).F)
    (hlt : (st.σ X.root).hF < (st'.σ W.root).h) : st'.Anc F W := by
  obtain ⟨c, hc, -⟩ := ProtocolBlocks.held_chain hR hX
  obtain ⟨c', hc', hmem, -⟩ := ProtocolBlocks.held_chain hR' hW
  obtain ⟨-, -, -, -, hF0, -⟩ := FG.chain_invariants _ _ _ hc
  have hC' := P.fg.certified hc'
  have hroot : (st.σ X.root).F ∈ P.fg.roots (c'.map Block.fgView) := by
    rcases Nat.eq_zero_or_pos (st.σ X.root).hF with h0 | h0
    · rw [hF0 h0]; exact List.mem_cons_self
    · obtain ⟨d, D, S, hd, hS, -⟩ := (ProtocolBlocks.held_certified hR hX).2.final h0
      obtain ⟨d', D', x, S', hd', hS', hx, -⟩ := hC'.leaves _ h0 hlt
      rw [← hC'.chain_eq] at hd'
      exact h hX hW hd hd' hS hS' ▸ hx
  obtain ⟨Y, hY, hYr⟩ : ∃ Y ∈ P.genesisBlock acp₀ :: c', Y.root = F.root := by
    simp only [FG.FGParams.roots, List.mem_cons, List.mem_map] at hroot
    rcases hroot with h0 | ⟨Y', hY', hYr⟩
    · exact ⟨_, List.mem_cons_self, (hFr.trans h0).symm⟩
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hY'
    exact ⟨Y, List.mem_cons_of_mem _ hY, hYr.trans hFr.symm⟩
  obtain ⟨hYm, hYW⟩ := hmem Y hY
  exact hU.1 (hsub' hYm) (hsub hF) hYr ▸ hYW

/-- **Finalized chains agree** where finality counts agree with crossings, both ways. -/
theorem final_compatible_of {U : Set (NodeBlock P ACP)} (hU : Coherent U) (hR : st.Reachable acp₀)
    (hR' : st'.Reachable acp₀) (hsub : st.tree ⊆ U) (hsub' : st'.tree ⊆ U)
    (h : FinalCross st st') (h' : FinalCross st' st) :
    Consensus.Compatible (st.σ st.F.root).chain (st'.σ st'.F.root).chain := by
  -- one direction, for the smaller finalized height
  have key : ∀ {st st' : Store P ACP} {X W : NodeBlock P ACP}, st.Reachable acp₀ →
      st'.Reachable acp₀ → st.tree ⊆ U → st'.tree ⊆ U → FinalCross st st' →
      X ∈ st.tree → (st.σ X.root).F = st.F.root → W ∈ st'.tree → (st'.σ W.root).F = st'.F.root →
      (st.σ X.root).hF ≤ (st'.σ W.root).hF →
      Consensus.Compatible (st.σ st.F.root).chain (st'.σ st'.F.root).chain := by
    intro st st' X W R R' sub sub' h hX hXF hW hWF hle
    have hF := (cache_invariants P _ _ _ R).1
    have hF' := (cache_invariants P _ _ _ R').1
    obtain ⟨-, hcoh, -, -⟩ := accepted_tree P _ _ _ R'
    have hlt : (st.σ X.root).hF < (st'.σ W.root).h := by
      obtain ⟨-, h1, h2, -⟩ := FG.chain_invariants P.fg _ _ (ProtocolBlocks.held_certified R' hW).1
      omega
    have h1 := finalized_anc hU R R' sub sub' h hX hW hF hXF.symm hlt
    obtain ⟨-, ⟨F, hFt, hFr, h2⟩, -⟩ := entry_state_of_source P _ _ _ R' W hW
    obtain rfl : F = st'.F := hcoh.1 hFt hF' (hFr.trans hWF)
    have hFz : st.F ∈ st'.tree := by
      rcases h1.cases_head with e | ⟨C, hC, -⟩
      · exact e ▸ hW
      · exact hC.1
    rw [ProtocolBlocks.σ_eq_of_mem R R' hU.1 sub sub' hF hFz]
    exact (Anc.total hcoh h1 h2).imp (anc_prefix R') (anc_prefix R')
  obtain ⟨-, -, -, -, -, -, X, hX, hXF⟩ := cache_invariants P _ _ _ hR
  obtain ⟨-, -, -, -, -, -, W, hW, hWF⟩ := cache_invariants P _ _ _ hR'
  rcases le_total (st.σ X.root).hF (st'.σ W.root).hF with hle | hle
  · exact key hR hR' hsub hsub' h hX hXF hW hWF hle
  · exact (key hR' hR hsub' hsub h' hW hWF hX hXF hle).symm

/-- **Finalized chains agree** at two nodes, each honest at a time up to `b`. -/
theorem CertsAgree.final_compatible {A : NodeAC P} {H : Time → Set (Fin P.n)} {tr : RunTrace A}
    {b : Time} (h : CertsAgree tr H b) {U : Set A.Blk}
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    {y z : Fin P.n} {i k : Nat} {t u : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) (hu : 0 ≤ u) (hub : u ≤ b)
    (hk : ∀ q < k, tr.time q ≤ u) (hz : z ∈ H u) :
    Consensus.Compatible ((tr.state y i).fg.σ (tr.state y i).fg.F.root).chain
      ((tr.state z k).fg.σ (tr.state z k).fg.F.root).chain := by
  have reach : ∀ {y : Fin P.n} {i : Nat} {t : Time}, 0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t →
      (tr.state y i).fg.Reachable A.genesisPayload ∧ (tr.state y i).fg.tree ⊆ U := by
    intro y i t ht hi hy
    rw [← RunTrace.storesFG_iff.1 hst y i t ht hi hy]
    refine ⟨?_, hr.tree_subset y i t ht hi hy⟩
    have h := Store.store_reachable_of_exec (hr.exec_upTo ht) hy i
    rwa [FGTrace.store, Trace.upTo_state tr.projFG y hi] at h
  obtain ⟨R, sub⟩ := reach ht hi hy
  obtain ⟨R', sub'⟩ := reach hu hk hz
  exact final_compatible_of hr.coherent R R' sub sub'
    (fun hX hW => h.final ⟨t, ht, htb, hi, hy, hX⟩ ⟨u, hu, hub, hk, hz, hW⟩)
    (fun hX hW => h.final ⟨u, hu, hub, hk, hz, hX⟩ ⟨t, ht, htb, hi, hy, hW⟩)

end Consensus.Goldilocks
end
