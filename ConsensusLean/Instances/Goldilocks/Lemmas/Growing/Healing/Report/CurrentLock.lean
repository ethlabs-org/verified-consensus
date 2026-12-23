module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.LockLocal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Window.ProposalViable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.OptimisticWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HonestProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Current-lock origins and passage -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State} {hold : Time}

/-- A current-label lock in the read point comes from an optimistic write no later than the cast. -/
theorem current_lock_write_readPoint_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    (hpos : 0 < e.msg.slot) {l : AC.Lock} (hl : l ∈ e.readPoint.locks)
    (hs : e.msg.slot ≤ l.slot) :
    l.slot = e.msg.slot ∧ ∃ a ≤ i, ∃ D CV, y ∈ H (tr.time a) ∧
      AC.OptimisticLockAt tr.projAC y a e.msg.slot D CV ∧
      sp.ts e.msg.slot ≤ tr.time a ∧
      ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧ Anc (tr.HonestBlocksAt H) L D := by
  have hr := ((Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo
    (hrun.time_nonneg i)).localRun
  obtain ⟨hslot, a, hai, D, CV, ho, ht, hL⟩ := AC.current_lock_write_readPoint hr hrun.vstart hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hpos hl hs
  obtain ⟨hat, ho⟩ := (AC.upTo_optimisticLockAt hrun.time_mono).mp ho
  exact ⟨hslot, a, hai, D, CV, hrun.antitone hat hy, ho, ht, hL⟩

section Passage

variable
    {g ΔF b : Time} {s₀ p M : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts p + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hsp : s₀ ≤ p) (hp0 : 0 < p)
    (hpb : sp.ts p + sp.Δ ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts p + sp.Δ)) (hdes : z = proposer p)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = p)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = p)
    (hmargin : s₀ + 2 * sp.k ≤ p)
    {l : AC.Lock} (hl : l ∈ e.readPoint.locks) (hlive : p ≤ l.slot + sp.k)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ ell.frame.tree)
    (hBr : B.root = l.block) (hK : CommitteeHalfUpTo tr H K g b)

include hframe hrun hnc hsvc hawake hf hcatch hnr hm hsp hp0 hpb hz hdes hP hPs
  hy hc hes hmargin hl hlive hB hBr hK

/-- Older lock passage assembled from regular propagation and the writer's viable witness. -/
private theorem older_lock_prefix_transfer_primed (holder : l.slot < p) :
    Anc (tr.HonestBlocksAt H) B P := by
  have hΔ := sp.toParams.hΔ
  have hm₀ : gbar g ≤ sp.ts s₀ := by linarith
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hU := hac.localRun.coherent
  have hr := (hac.upTo (hrun.time_nonneg i)).localRun
  obtain ⟨hΦ, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc.1
  have hslot : sp.slot (tr.time i) = p :=
    (Compose.Growing.castAt_spec_at hrun hnc hy hc).2.1.symm.trans hes
  have hhigh := (Compose.Growing.cast_time_at hrun hnc hy hc).2
  rw [hes] at hhigh
  -- the lock was written at a cut `a`, and `B` is below the viable ancestor of its selection `D`
  obtain ⟨l₀, hl₀, hs, B₀, hB₀, hBr₀, C, hC, hCr, hCB⟩ :=
    AC.readPoint_locks_below_stored hr hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)
      (show 0 < sp.slot (tr.time i) by omega) l hl (show l.slot ≠ sp.slot (tr.time i) by omega)
  obtain rfl : C = B := hΦ.coherent.1 hC hB (hCr.trans hBr.symm)
  obtain ⟨a, hai, ellw, D, ha, hD, ho, M, hM, hMr, hMA⟩ :=
    AC.lock_selection_candidate_provenance hr hrun.vstart hy i l₀ hl₀
  obtain rfl : M = B₀ := hU.1 hM (hsub hB₀) (hMr.trans hBr₀.symm)
  rw [← hs] at ho
  obtain ⟨hat, ha⟩ := (Trace.upTo_callAt _).mp ha
  have hya := hrun.antitone hat hy
  obtain ⟨hΦw, hsubw⟩ := Compose.Growing.frameIn_at hrun hnc hya ha
  have hCA := (hCB.mono hsub).trans hMA
  have hCD := hCA.trans ((AC.viableAncestor_anc hΦw hD).2.mono hsubw)
  -- the proposal extends the head of its proposal call
  subst hdes
  obtain ⟨-, ip, ellp, d, pay, hcp, hcallp, hpay, hip, hparent, -⟩ :=
    honestProposalRun_of_proposesAt_at hrun hnc hz rfl hP hPs
  have hip : tr.time ip = sp.ts p := hip
  have hzip : proposer p ∈ H (tr.time ip) := hrun.antitone (by rw [hip]; linarith) hz
  have hdomP := (proposal_viable_at_cast_primed_at' hframe hrun hnc hsvc hf hnr hm₀ hsp hp0
    hpb hz rfl hP hPs hy hc hes).2
  obtain ⟨hΦp, hsubp⟩ := Compose.Growing.frameIn_at hrun hnc hzip hcp
  have hHP : Anc (tr.HonestBlocksAt H) d.head P := .single ⟨hsubp (hΦp.viableHeads_subset
    (proposal_parent_viable_full_frame_at hrun hnc hzip hf (by linarith) hcp hcallp
      (hip.trans (sp.slotTime_eq p).symm) hpay)), hsub hdomP.1.1, hparent⟩
  have horigin : ((∃ CV, AC.FastUpdateAt tr.projAC y a l.slot D CV) ∨
      AC.SlowLockAt tr.projAC y a l.slot D) ∨
      ∃ CV, AC.OptimisticLockAt tr.projAC y a l.slot D CV := by
    rcases ho with ⟨-, CV, hfast | hop⟩ | ⟨-, ellu, E, hu, hE, hDs⟩
    · exact Or.inl (Or.inl ⟨CV, ((AC.upTo_fastUpdateAt hrun.time_mono).mp hfast).2⟩)
    · exact Or.inr ⟨CV, ((AC.upTo_optimisticLockAt hrun.time_mono).mp hop).2⟩
    · rw [Compose.Growing.projAC_upTo_state hrun hat] at hE hDs
      exact Or.inl (Or.inr ⟨ellu, E, ((AC.upTo_updateAt hrun.time_mono).mp hu).2, hE, hDs⟩)
  rcases horigin with horigin | ⟨CV, hop⟩
  · have ht : tr.time a = sp.ts l.slot + 6 * sp.Δ := by
      rcases horigin with ⟨_, _, _, hu, _⟩ | ⟨_, _, hu, _⟩ <;> exact hu.2.2.1
    have hgap : l.slot + 2 ≤ p := Compose.ts_add_two_le ((ht.symm.trans_le hat).trans hhigh)
    exact hCD.trans (((Healing.PU.regular_later_heads_at hframe hrun hnc hsvc hawake hf hcatch hnr
      (by omega) (by omega) (by omega) hm hgap hpb hya horigin hK p (by omega) le_rfl).2 hgap
      _ ip ellp hzip hcp hcallp hip d pay hpay).trans hHP)
  have hts : sp.ts s₀ ≤ sp.ts l.slot := (AC.ts_le_iff sp).2 (by omega)
  obtain ⟨hlow, hearly⟩ := Compose.Growing.optimistic_time_at hrun hop
  rcases Frame.ancestorCandidate_iff.mp
    (Frame.isViableAncestor_iff.mp (AC.viableAncestor_spec hΦw hD)).2.1 with hbelow | hAv
  · exact (unlocked_image_below_write_root_at hrun hnc hy hai.le ha hc.1 hCB hMA hbelow).trans
      ((Frame.mem_viableTree_iff.mp hdomP).2.1.mono hsub)
  · obtain ⟨Q, hQ, hvQ, hAQ⟩ := Frame.viableTree_witness hAv
    exact (hCA.trans ((Shadow.PU.Growing.optimistic_later_heads_of_early_witness_at hrun hnc hsvc
      hawake hf hcatch hnr (hm₀.trans hts) hpb (hframe.mono hts le_rfl) hya hop
      ((AC.viableAncestor_anc hΦw hD).2.mono hsubw) hya hlow hearly ha hQ hvQ (hAQ.mono hsubw) hK p
      (by omega) le_rfl).2 _ ip ellp hzip hcp hcallp hip d pay hpay)).trans hHP

/-- The stock passage conclusion over the shadow run and primed window. -/
theorem current_lock_passage_of_regular_base_primed_at' :
    P ∈ ell.frame.viableHeads ∧
      P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame p) ∧
      (Anc (tr.HonestBlocksAt H) B P ∨
        (l.slot = p ∧ ∃ a ≤ i, ∃ D CV, y ∈ H (tr.time a) ∧
          AC.OptimisticLockAt tr.projAC y a p D CV ∧ sp.ts p ≤ tr.time a ∧
          Anc (tr.HonestBlocksAt H) B D)) := by
  have hm₀ : gbar g ≤ sp.ts s₀ := by linarith [sp.toParams.hΔ]
  obtain ⟨hvP, hdomP⟩ := proposal_viable_at_cast_primed_at' hframe hrun hnc hsvc hf hnr hm₀ hsp hp0
    hpb hz hdes hP hPs hy hc hes
  refine ⟨hvP, hdomP, ?_⟩
  by_cases hcurrent : p ≤ l.slot
  · obtain ⟨hs, a, hai, D, CV, hya, hop, ht, C, hC, hCr, hCD⟩ :=
      current_lock_write_readPoint_at hrun hnc hy hc (hes ▸ hp0) hl
        (hes ▸ hcurrent)
    have hPhi := Compose.Growing.frameIn_at hrun hnc hy hc.1
    have hcoh := Compose.Growing.honestBlocksAt_coherent hrun hnc
    obtain rfl : C = B := hcoh.1 hC (hPhi.2 hB) (hCr.trans hBr.symm)
    rw [hes] at hs hop ht
    exact Or.inr ⟨hs, a, hai, D, CV, hya, hop, ht, hCD⟩
  · exact Or.inl (older_lock_prefix_transfer_primed hframe hrun hnc hsvc hawake hf
      hcatch hnr hm hsp hp0 hpb hz hdes hP hPs hy hc hes hmargin hl hlive hB hBr hK
      (Nat.lt_of_not_ge hcurrent))

end Passage

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
