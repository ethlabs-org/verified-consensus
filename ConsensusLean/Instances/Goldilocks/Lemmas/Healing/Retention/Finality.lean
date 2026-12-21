module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.HeldSafety
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache

public section

/-! # Goldilocks Healing: finalized ancestry and viable frame heads

G1.2 at strict height (for a low finalized height `d ≤ H`): the cut
step's conclusion for `Σ.F` when `Σ.J` is low. The finalized pair of a state names the entry of
its height (`fin_pair_self_entry`: a pending pair is a past justification, at the entry of
the justified height), so `Σ.F ⪯ Σ.J` is finalized at a height `≤ Σ.h_j`.
By `finalized_anc_of_height_lt_of_run`, it is below every honest block of greater state height. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

namespace Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- The finalized pair is the initial pair or has a held self-entry witness. -/
theorem fin_pair_self_entry (hr : st.Reachable acp₀) {X : NodeBlock P ACP}
    (hX : X ∈ st.tree) :
    ((st.σ X.root).F = P.genesisRoot ∧ (st.σ X.root).hF = 0) ∨ ∃ W ∈ st.tree,
      W.root = (st.σ X.root).F ∧ (st.σ W.root).h = (st.σ X.root).hF ∧
      (st.σ W.root).Th = W.root := by
  exact Consensus.ProtocolBlocks.fin_pair_self_entry hr hX

end Store

/-- A retained justification at least as high as a replay-finalized target covers that
target. At equal height the retained carrier supplies the common descendant and self-entries. -/
theorem replay_finalized_below_justification {P : Params} {ACP : Type} {acp₀ : ACP}
    {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (hr : FGLocalRun acp₀ H U tr) {x y : Fin P.n} (hx : x ∈ H) (hy : y ∈ H) {i j : Nat}
    (hA : (tr.store x i).CertsAgreeWith (tr.store y j)) {B X Y J : NodeBlock P ACP}
    (hB : B ∈ (tr.store x i).tree) (hX : X ∈ (tr.store x i).tree)
    (hXr : X.root = ((tr.store x i).σ B.root).F)
    (hY : Y ∈ (tr.store y j).tree) (hJ : J ∈ (tr.store y j).tree)
    (hJr : J.root = ((tr.store y j).σ Y.root).J)
    (hh : ((tr.store x i).σ B.root).hF ≤ ((tr.store y j).σ Y.root).hj) :
    Anc U X J := by
  exact Consensus.ProtocolBlocks.replay_finalized_below_justification hr hx hy hA hB hX hXr hY hJ
    hJr hh

/-- Successful acceptance transfers replay finality into the actual cache when the old
cache is below the target. The inserted store is used only through its actual post-state. -/
theorem accepted_replay_finalized_cached {P : Params} {ACP : Type} {acp₀ : ACP}
    {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (hr : FGLocalRun acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H) {k : Nat}
    (hA : (tr.store y (k + 1)).CertsAgreeWith (tr.store y (k + 1))) {B X : NodeBlock P ACP}
    (ha : tr.AcceptAt y k B) (hX : X ∈ (tr.store y (k + 1)).tree)
    (hXr : X.root = ((tr.store y (k + 1)).σ B.root).F)
    (hFX : Anc U (tr.store y k).F X) : Anc U X (tr.store y (k + 1)).F := by
  exact Consensus.ProtocolBlocks.accepted_replay_finalized_cached hr hy hA ha hX hXr hFX

variable {sp : ACParams}
  {tr : GoldilocksTrace sp} {K : AC.CommitteeDict sp.n} {H : Set (Fin sp.n)}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {g ΔF a : Time}
  {proposer : Nat → Fin sp.n} {ini : Fin sp.n → (goldilocksNode sp).State}

/-- Stock: the certificates of two honest stores of a run agree when fewer than `2q − n` validators
are faulty. -/
theorem certsAgreeWith_of_run [sp.toParams.fg.StockRule]
    (hrun : GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    (hf : Hᶜ.ncard < 2 * sp.toParams.fg.q - sp.n) {y z : Fin sp.n} (hy : y ∈ H) (hz : z ∈ H)
    (k m : Nat) : (tr.state y k).fg.CertsAgreeWith (tr.state z m).fg := by
  have h := ProtocolBlocks.certsAgreeWith_of_run (Compose.fg_projection_from
    (fun y _ => Compose.requirements_from sp (hrun.vstart y))
    hrun.genesis_root_ok hrun.toLocalRun hnc) hf hy hz k m
  simpa only [FGTrace.store, Compose.projFG_state hrun.toLocalRun hy,
    Compose.projFG_state hrun.toLocalRun hz] using h

/-- **G1.2 over the run** (claims G1.2, G1.3, G0.5). A block `F` finalized by the state of a
held `X` in an honest store is an ancestor of every honest block `W` whose state height exceeds the
finalized height, when the certificates of the two stores agree. -/
theorem finalized_anc_of_height_lt_of_run (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y z : Fin sp.n} (hy : y ∈ H) (hz : z ∈ H) {k m : Nat}
    (hA : (tr.state y k).fg.CertsAgreeWith (tr.state z m).fg)
    {X F W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : X ∈ (tr.state y k).fg.tree) (hF : F ∈ (tr.state y k).fg.tree)
    (hFr : F.root = ((tr.state y k).fg.σ X.root).F) (hW : W ∈ (tr.state z m).fg.tree)
    (hlt : ((tr.state y k).fg.σ X.root).hF < ((tr.state z m).fg.σ W.root).h) :
    Anc (tr.HonestBlocks H) F W :=
  have hsub : (tr.state z m).fg.tree ⊆ tr.HonestBlocks H := fun _ hB => ⟨z, hz, m, hB⟩
  (ProtocolBlocks.finalized_anc_of_safe (Compose.fg_reachable hrun.toLocalRun hy k)
    (Compose.fg_reachable hrun.toLocalRun hz m)
    (Compose.honest_blocks_coherent hrun.toLocalRun hnc) (fun _ hB => ⟨y, hy, k, hB⟩) hsub
    hA hX hF hFr hW hlt).mono hsub

/-- A held block at or above `hmax - 1` is a viable frame head if it extends `J` when its
height is not above `hj`. In that case `F ⪯ J ⪯ X`; otherwise strict height gives `F ⪯ X`. -/
theorem viable_head_of_height (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    (hA : (tr.state y i).fg.CertsAgreeWith (tr.state y i).fg)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state y i).fg.tree)
    (hh : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ X.root).h)
    (hJ : ((tr.state y i).fg.σ X.root).h ≤ (tr.state y i).fg.hj →
      (tr.state y i).fg.Anc (tr.state y i).fg.J X) :
    (tr.state y i).fg.Anc (tr.state y i).fg.F X ∧
      X ∈ (tr.state y i).fg.toFrame.tree ∧ X ∈ (tr.state y i).fg.toFrame.viableHeads := by
  have hr := Compose.fg_reachable hrun.toLocalRun hy i
  have hj := ProtocolBlocks.hj_lt_hmax_of_reachable hr
  have hFX : (tr.state y i).fg.Anc (tr.state y i).fg.F X := by
    by_cases h : ((tr.state y i).fg.σ X.root).h ≤ (tr.state y i).fg.hj
    · exact (Goldilocks.Store.cache_invariants _ _ _ _ hr).2.2.1.trans (hJ h)
    · exact ProtocolBlocks.F_anc_of_hj_lt_of_safe hr hr
        (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1 subset_rfl subset_rfl hA hX
        (not_le.1 h)
  have hv : (tr.state y i).fg.IsViable X := by
    change _ ∨ (_ ∧ _)
    by_cases hm : (tr.state y i).fg.hmax ≤ ((tr.state y i).fg.σ X.root).h
    · exact Or.inl hm
    refine Or.inr ⟨by omega, ?_⟩
    by_cases hg : (tr.state y i).fg.hj + 1 < (tr.state y i).fg.hmax
    · exact Or.inl hg
    exact Or.inr (hJ (by omega))
  exact ⟨hFX, ⟨hX, hFX⟩, ⟨hX, hFX, hv⟩⟩

end Consensus.Goldilocks.Healing

end
