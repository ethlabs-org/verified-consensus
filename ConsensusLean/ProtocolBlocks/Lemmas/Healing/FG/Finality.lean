module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Crossing
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.CutBase
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates

/-! # When a replayed finalization reaches the cache

The finalized pair of a held state has its own entry held, a cached justification at least as high
covers it, and accepting the block that finalizes it moves `Σ.F` there
(`accepted_replay_finalized_cached`). -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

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

end

/-- A retained justification at least as high as a replay-finalized target covers that
target. At equal height the retained carrier supplies the common descendant and self-entries. -/
theorem replay_finalized_below_justification {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (hr : FGLocalRun acp₀ H U tr) {x y : Fin P.n} (hx : x ∈ H) (hy : y ∈ H) {i j : Nat}
    (hA : (tr.store x i).CertsAgreeWith (tr.store y j)) {B X Y J : NodeBlock P ACP}
    (hB : B ∈ (tr.store x i).tree) (hX : X ∈ (tr.store x i).tree)
    (hXr : X.root = ((tr.store x i).σ B.root).F)
    (hY : Y ∈ (tr.store y j).tree) (hJ : J ∈ (tr.store y j).tree)
    (hJr : J.root = ((tr.store y j).σ Y.root).J)
    (hh : ((tr.store x i).σ B.root).hF ≤ ((tr.store y j).σ Y.root).hj) :
    Anc U X J := by
  have hrx := Goldilocks.Store.store_reachable hr hx i
  have hry := Goldilocks.Store.store_reachable hr hy j
  have subx := hr.tree_subset x hx i
  have suby := hr.tree_subset y hy j
  have hgen := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hry).2.2
  rcases fin_pair_self_entry hrx hB with ⟨hg, -⟩ | ⟨X', hX', hX'r, hXh, hXT⟩
  · rw [hr.coherent.1 (subx hX) (suby hgen.1) (hXr.trans hg)]
    exact (hgen.2 J hJ).mono suby
  obtain rfl : X' = X := hr.coherent.1 (subx hX') (subx hX) (hX'r.trans hXr.symm)
  have cover : ∀ W ∈ (tr.store y j).tree,
      ((tr.store x i).σ B.root).hF < ((tr.store y j).σ W.root).h → (tr.store y j).Anc X' W :=
    fun W hW => finalized_anc_of_safe hrx hry hr.coherent subx suby hA hB hX hXr hW
  by_cases hlt : ((tr.store x i).σ B.root).hF < ((tr.store y j).σ J.root).h
  · exact (cover J hJ hlt).mono suby
  obtain ⟨J', hJ', hJ'r, hJY, hcase⟩ := J_entry_of_reachable hry hY
  obtain rfl : J' = J := hr.coherent.1 (suby hJ') (suby hJ) (hJ'r.trans hJr.symm)
  have hJT : ((tr.store y j).σ J'.root).Th = J'.root := by
    rcases hcase with rfl | hcase
    · rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl,
        Store.Reachable.σ_genesis hry]; rfl
    · exact hcase.2
  have hXY := cover Y hY (hh.trans_lt (hj_lt_h hry hY))
  have hXt : X' ∈ (tr.store y j).tree := by
    by_cases he : X' = Y
    · exact he ▸ hY
    · exact (Anc.mem hXY he).1
  have hσ := Goldilocks.Store.σ_eq_of_held hr hx hy hX hXt
  have hJh := J_height_le hry hY hJ hJr
  obtain rfl : X' = J' := self_entries_eq hry hXt hJ hXY hJY (by rw [← hσ, hXh]; omega)
    (by rw [← hσ]; exact hXT) hJT
  exact .refl

/-- Cache acceptance uses the actual inserted post-state, independently of its quorum law.
The two replay premises are supplied by selected-certificate safety and replay geometry. -/
theorem accepted_replay_finalized_cachedWith {P : Goldilocks.Params} {ACP : Type}
    {pre post : Store P ACP} {B X : NodeBlock P ACP} {σ : FG.ChainState P.n}
    (hp : post = (Goldilocks.Store.updateFinality
      { pre with blocks := Function.update pre.blocks B.root (some B),
                 σ := Function.update pre.σ B.root σ } σ).addAtts B.fgPayload)
    (hX : X ∈ post.tree) (hXr : X.root = (post.σ B.root).F)
    (hFX : post.Anc pre.F X) (hmono : post.Anc pre.F post.F)
    (hXB : post.Anc X B) (hfin : (post.σ B.root).hF ≤ (post.σ B.root).hj)
    (hlimits : (post.σ B.root).hj < (post.σ B.root).h)
    (hJ : ∃ J ∈ post.tree, J.root = (post.σ B.root).J ∧ post.Anc X J)
    (hcacheJ : pre.J ∈ post.tree ∧ ∃ Y ∈ post.tree,
      (post.σ Y.root).J = pre.J.root ∧ (post.σ Y.root).hj = pre.hj)
    (hmax : ∃ M ∈ post.tree, (post.σ M.root).h = pre.hmax)
    (hbelowJ : ∀ Y ∈ post.tree, ∀ J ∈ post.tree, J.root = (post.σ Y.root).J →
      (post.σ B.root).hF ≤ (post.σ Y.root).hj → post.Anc X J)
    (hcover : ∀ W ∈ post.tree, (post.σ B.root).hF < (post.σ W.root).h → post.Anc X W) :
    post.Anc X post.F := by
  classical
  let ins : Store P ACP :=
    { pre with blocks := Function.update pre.blocks B.root (some B),
               σ := Function.update pre.σ B.root σ }
  obtain ⟨atts, hatts⟩ := Goldilocks.Store.addAtts_eq (ins.updateFinality σ) B.fgPayload
  have heq : post = { ins.updateFinality σ with atts := atts } := hp.trans hatts
  have hb : post.blocks = ins.blocks := by
    rw [heq]; exact (Goldilocks.Store.updateFinality_spec ins σ).1
  have hs : post.σ = ins.σ := by
    rw [heq]; exact (Goldilocks.Store.updateFinality_spec ins σ).2.1
  have ht : post.tree = ins.tree := Goldilocks.Store.tree_congr hb
  have hB : B ∈ post.tree := by
    change post.blocks B.root = some B
    rw [hb]; simp [ins]
  by_cases he : pre.F = X
  · exact he ▸ hmono
  have hXF : ins.blocks (ins.σ B.root).F = some X := by
    rw [← hs, ← hb, ← hXr]; exact hX
  obtain ⟨J, hJ, hJr, hXJ⟩ := hJ
  have hafter : (Goldilocks.Store.afterJustification P ACP ins (ins.σ B.root)).Anc X
      (Goldilocks.Store.afterJustification P ACP ins (ins.σ B.root)).J := by
    have hlookup : ins.blocks (ins.σ B.root).J = some J := by
      rw [← hs, ← hb, ← hJr]; exact hJ
    have hFJ : ins.Anc ins.F J := by
      change Anc ins.tree pre.F J
      rw [← ht]; exact hFX.trans hXJ
    unfold Goldilocks.Store.afterJustification
    simp only [hlookup]
    split_ifs with htake
    · change Anc ins.tree X J
      rw [← ht]; exact hXJ
    · have hn : ¬ Goldilocks.Store.LexLt (pre.hj, pre.J.root) ((post.σ B.root).hj,
          (post.σ B.root).J) := by
        intro hn
        exact htake ⟨hFJ, by simpa only [hs] using hn⟩
      have hh : (post.σ B.root).hj ≤ pre.hj := by
        by_contra h
        exact hn (Or.inl (by omega))
      obtain ⟨hJpre, Y, hY, hYJ, hYh⟩ := hcacheJ
      change Anc ins.tree X pre.J
      rw [← ht]
      exact hbelowJ Y hY pre.J hJpre hYJ.symm (hfin.trans (hh.trans hYh.symm.le))
  have hv : ({ ins with hmax := max ins.hmax (ins.σ B.root).h } :
      Store P ACP).HasViableDescendant X := by
    obtain ⟨M, hM, hMh⟩ := hmax
    have hm : ∃ W ∈ post.tree, (post.σ W.root).h = max pre.hmax (post.σ B.root).h := by
      by_cases h : pre.hmax ≤ (post.σ B.root).h
      · exact ⟨B, hB, (max_eq_right h).symm⟩
      · exact ⟨M, hM, by rw [hMh, max_eq_left (le_of_not_ge h)]⟩
    obtain ⟨W, hW, hWh⟩ := hm
    have hXW := hcover W hW
      ((hfin.trans_lt hlimits).trans_le (hWh ▸ le_max_right _ _))
    refine ⟨W, ht ▸ hW, ?_, Or.inl ?_⟩
    · change Anc ins.tree X W; rw [← ht]; exact hXW
    · change max ins.hmax (ins.σ B.root).h ≤ (ins.σ W.root).h
      rw [← hs]
      exact hWh.ge
  have hc := Goldilocks.Store.cache_acceptance P ACP ins B X
    (ht ▸ hB) (by rw [← hs]; exact hlimits) hXF
    (by change Anc ins.tree X B; rw [← ht]; exact hXB)
    (by change Anc ins.tree pre.F X; rw [← ht]; exact hFX) he hafter hv
  rw [show ins.σ B.root = σ by simp [ins]] at hc
  have hF : post.F = (ins.updateFinality σ).F := by rw [heq]
  have htree : (ins.updateFinality σ).tree = post.tree :=
    Goldilocks.Store.tree_congr ((Goldilocks.Store.updateFinality_spec ins σ).1.trans hb.symm)
  change Anc (ins.updateFinality σ).tree X (ins.updateFinality σ).F at hc
  rw [htree, ← hF] at hc
  exact hc

/-- Successful acceptance transfers replay finality into the actual cache when the old
cache is below the target. The inserted store is used only through its actual post-state. -/
theorem accepted_replay_finalized_cached {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) {k : Nat}
    (hA : (tr.store y (k + 1)).CertsAgreeWith (tr.store y (k + 1))) {B X : NodeBlock P ACP}
    (ha : tr.AcceptAt y k B) (hX : X ∈ (tr.store y (k + 1)).tree)
    (hXr : X.root = ((tr.store y (k + 1)).σ B.root).F)
    (hFX : Anc U (tr.store y k).F X) : Anc U X (tr.store y (k + 1)).F := by
  classical
  let pre := tr.store y k
  let post := tr.store y (k + 1)
  have hpre := Goldilocks.Store.store_reachable hr hy k
  have hpost := Goldilocks.Store.store_reachable hr hy (k + 1)
  have hab := Goldilocks.Store.accept_onBlock hr hy ha
  obtain ⟨pr, σ, _, _, _, _, _, hp⟩ := Goldilocks.Store.onBlock_eq_some hab
  let ins : Goldilocks.Store P ACP :=
    { pre with blocks := Function.update pre.blocks B.root (some B),
               σ := Function.update pre.σ B.root σ }
  have hp' : post = (ins.updateFinality σ).addAtts B.fgPayload := hp
  obtain ⟨atts, hatts⟩ := Goldilocks.Store.addAtts_eq (ins.updateFinality σ) B.fgPayload
  have heq : post = { ins.updateFinality σ with atts := atts } := hp'.trans hatts
  have hb : post.blocks = ins.blocks := by
    rw [heq]; exact (Goldilocks.Store.updateFinality_spec ins σ).1
  have hs : post.σ = ins.σ := by
    rw [heq]; exact (Goldilocks.Store.updateFinality_spec ins σ).2.1
  have ht : post.tree = ins.tree := Goldilocks.Store.tree_congr hb
  have hB : B ∈ post.tree := by
    change post.blocks B.root = some B
    rw [hb]; simp [ins]
  have hσ : post.σ B.root = σ := by rw [hs]; simp [ins]
  have sub := hr.tree_subset y hy (k + 1)
  have hFX' : post.Anc pre.F X := Goldilocks.Store.anc_of_U hr hy hFX hX
  have hXB : post.Anc X B := by
    obtain ⟨_, ⟨X', hX', hX'r, hX'B⟩, _⟩ :=
      Goldilocks.Store.entry_state_of_source P ACP acp₀ _ hpost B hB
    have h := hr.coherent.1 (sub hX') (sub hX) (hX'r.trans hXr.symm)
    exact h ▸ hX'B
  have hlimits := Goldilocks.Store.entry_input hpost B.root
  have hfin : (post.σ B.root).hF ≤ (post.σ B.root).hj := by
    obtain ⟨c, _, _, _, hc⟩ := Goldilocks.Store.chain_state_of_chain P ACP acp₀ _ hpost B hB
    exact (FG.chain_invariants P.fg _ _ hc).2.1
  obtain ⟨J, hJ, hJr, _⟩ :=
    (Goldilocks.Store.entry_state_of_source P ACP acp₀ _ hpost B hB).2.2
  have hXJ : post.Anc X J := Goldilocks.Store.anc_of_U hr hy
    (replay_finalized_below_justification hr hy hy hA hB hX hXr hB hJ hJr hfin) hJ
  refine (accepted_replay_finalized_cachedWith hp hX hXr hFX'
    ((Goldilocks.Store.finalized_monotone P ACP _).1 B _ hab) hXB hfin hlimits.2.1
    ⟨J, hJ, hJr, hXJ⟩ ?_ ?_ ?_ ?_).mono sub
  · obtain ⟨_, hJpre, _, ⟨Y, hY, hYJ, hYh⟩, _⟩ :=
      Goldilocks.Store.cache_invariants P ACP acp₀ _ hpre
    have hJpost := (Goldilocks.Store.held_mono hr hy (Nat.le_succ k) hJpre).1
    have hYpost := Goldilocks.Store.held_mono hr hy (Nat.le_succ k) hY
    exact ⟨hJpost, Y, hYpost.1, by rw [hYpost.2]; exact hYJ,
      by rw [hYpost.2]; exact hYh⟩
  · obtain ⟨_, _, _, _, _, ⟨M, hM, hMh⟩, _⟩ :=
      Goldilocks.Store.cache_invariants P ACP acp₀ _ hpre
    have hm := Goldilocks.Store.held_mono hr hy (Nat.le_succ k) hM
    exact ⟨M, hm.1, by rw [hm.2]; exact hMh⟩
  · intro Y hY J hJ hJr hh
    exact Goldilocks.Store.anc_of_U hr hy
      (replay_finalized_below_justification hr hy hy hA hB hX hXr hY hJ hJr hh) hJ
  · intro W hW hlt
    exact Goldilocks.Store.anc_of_U hr hy
      (finalized_anc_of_lt_fg hr hy hy hA hB hX hXr hW hlt) hW

end Consensus.ProtocolBlocks

end
