module
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC

public section

/-! # Finalized observations below warm shadow vote heads -/

/-! ## The head walk below a finalized ancestor

Below a common finalized ancestor of all viable heads, the best-child step of the viable-domain
walk is forced by geometry alone (`isBest_of_viable_floor`), so the head extends that ancestor
(`finalized_floor_anc_getHead`). -/

section FinalizedHead

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}

/-- Below a common finalized ancestor of all viable heads, the viable-domain
path is forced by geometry alone. No supporter or score bound is needed. -/
private theorem isBest_of_viable_floor {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    {dom : Set (Blk sp.n FGP)} (hdom : dom ⊆ Φ.tree)
    {F X C : Blk sp.n FGP}
    (hfloor : ∀ Q ∈ Φ.viableHeads, Φ.Anc F Q)
    (hXF : Φ.Anc X F) (hne : X ≠ F)
    (hC : C ∈ Φ.viableTree dom) (hp : C.parent = some X.root)
    (hCF : Φ.Anc C F) (V : View sp.n) (t : Time) (σ : Int) :
    IsBest sp (headScore sp Φ V σ)
      {B | B ∈ Φ.viableTree dom ∧ B.parent = some X.root ∧
        headEligible sp Φ t V σ B} C := by
  have hCt := hdom hC.1
  have hXt : X ∈ Φ.tree := (Anc.mem hXF hne).1
  have hel : headEligible sp Φ t V σ C := by
    left
    rintro ⟨Q, hQ, hpar⟩
    have he : Q = X := hΦ.coherent.1 (hΦ.viableHeads_subset hQ) hXt
      (Option.some.inj (hpar.symm.trans hp))
    subst Q
    exact hne (Anc.antisymm hΦ.coherent hXF (hfloor X hQ))
  refine ⟨⟨hC, hp, hel⟩, fun D hD hDC => ?_⟩
  have hDt := hdom hD.1.1
  obtain ⟨Q, _, hQ, hDQ⟩ := hD.1.2.2
  have hcomp : Compatible Φ.tree D C := by
    rcases Anc.total hΦ.coherent hDQ (hfloor Q hQ) with hDF | hFD
    · exact Anc.total hΦ.coherent hDF hCF
    · exact Or.inr (hCF.trans hFD)
  have key : ∀ {B B' : Blk sp.n FGP}, B ∈ Φ.tree →
      B.parent = some X.root → B'.parent = some X.root → Φ.Anc B B' → B = B' := by
    intro B B' hB hpB hpB' hBB'
    by_contra hn
    rcases Relation.ReflTransGen.cases_tail hBB' with he | ⟨Y, hBY, e⟩
    · exact hn he.symm
    · have hYr : Y.root = X.root := Option.some.inj (e.2.2.symm.trans hpB')
      have hlt := hΦ.coherent.2 Y e.1 B hB
        (hpB.trans (congrArg some hYr.symm))
      have := (Anc.slot_le hΦ.coherent hBY).1
      omega
  exact (hDC (hcomp.elim (key hDt hD.2.1 hp)
    (fun h => (key hCt hp hD.2.1 h).symm))).elim

/-- If every viable head extends a common floor, a walk whose anchor is
below that floor reaches it regardless of scores. The witness is in the
actual walking domain, which may be frozen. -/
private theorem finalized_floor_anc_getHead {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    {dom : Set (Blk sp.n FGP)} (hdom : dom ⊆ Φ.tree)
    (hdomA : ∀ B ∈ dom, ∀ X, Φ.Anc X B → X ∈ dom)
    {F Y : Blk sp.n FGP} (hfloor : ∀ Q ∈ Φ.viableHeads, Φ.Anc F Q)
    (hY : Y ∈ dom) (hvY : Y ∈ Φ.viableHeads) (hFY : Φ.Anc F Y)
    (A : ACState sp.n) (t : Time) (V : View sp.n) (σ : Int)
    (hfa : Φ.Anc Φ.F (getAnchor sp A Φ t))
    (haF : Φ.Anc (getAnchor sp A Φ t) F) :
    Φ.Anc F (getHead sp A Φ t (Φ.viableTree dom) V σ) := by
  have hFt := mem_of_anc hFY (hdom hY)
  have hT : Φ.viableTree dom ⊆ Φ.tree := Frame.viableTree_subset.trans hdom
  rw [getHead_eq_ghost]
  refine anc_ghost_of_best hΦ.coherent hT (hΦ.finite.subset hT) hFt _ haF
    (Set.ncard_le_ncard (fun _ h => hT h.1) hΦ.finite) ?_
  intro X haX hXF hne
  obtain rfl | ⟨C, e, hCF⟩ := Relation.ReflTransGen.cases_head_iff.1 hXF
  · exact (hne rfl).elim
  have hCv : C ∈ Φ.viableTree dom :=
    Frame.mem_viableTree_iff.mpr ⟨hdomA Y hY C (hCF.trans hFY),
      (hfa.trans haX).tail e, Y, hY, hvY, hCF.trans hFY⟩
  exact ⟨C, isBest_of_viable_floor hΦ hdom hfloor hXF hne hCv e.2.2 hCF V t σ, hCF⟩

end Consensus.Goldilocks.AC

end FinalizedHead

namespace Consensus.Goldilocks.Healing.Growing.Shadow

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- The finalized root of a separate frame in the primed window, when at or above the cast's anchor,
is below the cast's head: a primed viable witness puts it below every viable head. -/
theorem fcRoot_anc_head_at_cast_at {lo hi : Time} {M : Nat}
    {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {z y : Fin sp.n} {c i : Nat}
    (hz : z ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {b : Time} (hf : CertsAgree tr H b) (hcb : tr.time c ≤ b) (hib : tr.time i ≤ b)
    (hclo : lo ≤ tr.time c) (hchi : tr.time c ≤ hi)
    (hilo : lo ≤ tr.time i) (hihi : tr.time i ≤ hi)
    {ellz ell : ACLabel (goldilocksNode sp)} (hcz : tr.projAC.CallAt z c ellz)
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    {Y : AC.Blk sp.n (List (FG.Att sp.n))}
    (hY : Y ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot)
    (hvY : Y ∈ ell.frame.viableHeads)
    (haF : Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ell.frame (tr.time i))
      ellz.frame.F) :
    Anc (tr.HonestBlocksAt H) ellz.frame.F
      (AC.getHead sp e.readPoint ell.frame (tr.time i)
        (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot))
        (AC.mergedVoteView sp e.readPoint ell.frame e.msg.slot) ((e.msg.slot : Int) - 1)) := by
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hU := hac.localRun.coherent
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc.1
  have hanchor := AC.fcRoot_anc_getAnchor hPhi e.readPoint (tr.time i)
  have hroot : ellz.frame.F = (tr.state z c).fg.F := by
    rw [Compose.Growing.frame_of_projAC_at hrun hz hcz, Node.frame_eq, Store.toFrame_F]
  rw [hroot] at haF ⊢
  have hfloor : ∀ Q ∈ ell.frame.viableHeads,
      ell.frame.Anc (tr.state z c).fg.F Q := by
    intro Q hQ
    have hQf := hPhi.viableHeads_subset hQ
    have hwit := Consensus.Goldilocks.Healing.Growing.early_witness_viable
      hrun hframe hy hilo hihi hc.1 hQ
    have hQt := hQf
    rw [Compose.Growing.frame_of_projAC_at hrun hy hc.1, Node.frame_eq, Store.toFrame_tree] at hQt
    have hFQ := hframe.finalized_below_descendant_at hrun hnc hz hy hy hf hcb hib hclo hchi
      hQt.1 hwit hQt.1 .refl
    exact ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hsub
      (AC.frame_mem_of_between sp hU hPhi hsub hQf hFQ ((hanchor.mono hsub).trans haF)) hFQ hQf
  exact Anc.mono hsub (AC.finalized_floor_anc_getHead hPhi (fun _ h => h.1)
    (AC.voterBlockTree_anc (hac.upTo (hrun.time_nonneg i)).localRun hrun.vstart hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)) hfloor hY hvY (hfloor Y hvY)
    e.readPoint (tr.time i) _ _ hanchor
    (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hsub (AC.getAnchor_mem hPhi.rooted.1 _ _) haF
      (AC.mem_of_anc (hfloor Y hvY) (hPhi.viableHeads_subset hvY))))

end Consensus.Goldilocks.Healing.Growing.Shadow

end
