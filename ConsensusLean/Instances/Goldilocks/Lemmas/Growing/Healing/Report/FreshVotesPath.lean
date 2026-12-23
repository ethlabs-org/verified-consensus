module
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.ParentStop
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalPath
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Frames
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesGeometry
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift

/-! # Fresh-vote proposal paths over the shadow run and `Generic.FrameWindow`

The stock `FreshVotesPath` endpoints restated over `Growing.GoldilocksRun` and the P-U window. -/

public section

namespace Consensus.Goldilocks.Healing.Growing.Shadow

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}
variable {hold : Time}

section Path

variable
  {g ΔF b : Time} {s₀ s M : Nat} {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
  (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts (s + 1 : Nat) + sp.Δ) M isTop J)
  {K : AC.CommitteeDict sp.n}
  (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
    (AC.committeeStart sp.genesisRoot K))
  (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
  (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
  (hf : CertsAgree tr H b)
  (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
  (hm : gbar g + 2 * sp.Δ ≤ sp.ts s) (hs₀ : s₀ ≤ s + 1)
  {z : Fin sp.n} (hz : z ∈ H (sp.ts (s + 1 : Nat) + sp.Δ))
  (hdesignated : z = proposer (s + 1))
  {k : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
  (hactual : tr.ProposesAt z k P) (hPs : P.slot = s + 1)
  {ip : Nat} {ellp : ACLabel (goldilocksNode sp)}
  {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
  (hcp : tr.projAC.CallAt z ip ellp) (hcall : ellp.call = .proposal)
  (hti : tr.time ip = sp.ts (s + 1 : Nat))
  (hpay : (AC.acProposal sp (tr.projAC.state z ip) ellp.frame (tr.time ip)).2 = some (d, pay))
  (hpayload : P.acPayload = pay) (hparent : P.parent = some d.head.root)
  {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
  {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
  (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
  (hhigh : tr.time i ≤ sp.ts (s + 1 : Nat) + sp.Δ) (hib : tr.time i ≤ b)
  (hPv : P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
  (hK : CommitteeHalfUpTo tr H K g b)

include hrun hti hz in
/-- The proposer is honest at its proposal call. -/
private theorem proposer_honest : z ∈ H (tr.time ip) :=
  hrun.antitone (by linarith [sp.toParams.hΔ]) hz

include hframe hrun hnc hf hs₀ hz hti hcp hy hc hes hhigh hib in
/-- A viable head of one of the two frames is one of the other when that frame holds it. -/
private theorem viableHead_iff {X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hXp : X ∈ ellp.frame.tree) (hXy : X ∈ ell.frame.tree) :
    X ∈ ell.frame.viableHeads ↔ X ∈ ellp.frame.viableHeads := by
  have hz' := proposer_honest hrun hz hti
  have hlo := hes ▸ (Compose.Growing.cast_time_at hrun hnc hy hc).1
  have hts : sp.ts s₀ ≤ sp.ts (s + 1 : Nat) := (AC.ts_le_iff sp).2 (by exact_mod_cast hs₀)
  have hiplo : sp.ts s₀ ≤ tr.time ip := hts.trans_eq hti.symm
  have hiphi : tr.time ip ≤ sp.ts (s + 1 : Nat) + sp.Δ := by linarith [sp.toParams.hΔ]
  exact ⟨fun h => viableHead_transfer_call_at hframe hrun hnc hz' hy hf (by linarith) hiplo hiphi
      (hts.trans hlo) hhigh hcp hc.1 h hXp,
    fun h => viableHead_transfer_call_at hframe hrun hnc hy hz' hf hib (hts.trans hlo) hhigh hiplo
      hiphi hc.1 hcp h hXy⟩

include hframe hrun hnc hsvc hawake hf hcatch hnr hm hs₀ hz hdesignated hactual hPs hcp hcall hti
  hpay hpayload hparent hy hc hes hhigh hib hPv hK in
/-- Above both anchors, the proposer's actual winner remains the voter's winner. -/
private theorem proposal_suffix_before
    (hdeadline : tr.time i = sp.ts (s + 1 : Nat) + sp.Δ)
    {X C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hstartX : ellp.frame.Anc d.start X) (hXQ : ellp.frame.Anc X d.head) (hne : X ≠ d.head)
    (hanchorX : Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) X)
    (hC : AC.IsBest sp (AC.headScore sp ellp.frame (AC.View.ofLists pay) s)
      {B | B ∈ ellp.frame.viableTree ellp.frame.tree ∧ B.parent = some X.root ∧
        AC.headEligible sp ellp.frame (tr.time ip) (AC.View.ofLists pay) s B} C) :
    AC.IsBest sp (AC.headScore sp ell.frame
      (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s)
      {B | B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)) ∧
        B.parent = some X.root ∧ AC.headEligible sp ell.frame (tr.time i)
          (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s B} C := by
  have hz' := proposer_honest hrun hz hti
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc.1
  obtain ⟨hPhip, hsubp⟩ := Compose.Growing.frameIn_at hrun hnc hz' hcp
  have hlo := hes ▸ (Compose.Growing.cast_time_at hrun hnc hy hc).1
  exact suffix_best_of_proposal_walk (Compose.Growing.honestBlocksAt_coherent hrun hnc)
    hPhip hsubp hPhi hsub (AC.proposal_slot (tr := tr.projAC) hti)
    (proposal_walk_end_at hrun hnc hz' hcp hpay) hPs hparent hPv
    (proposal_views_agree_before_at hrun hnc hsvc hawake hcatch hnr hm hz
      hdesignated hactual hPs ⟨hcp, hcall, d, hpay⟩ hti hpayload hy hc hes hdeadline hPv.1.1 hib hK)
    (fun X B hXt hrootX hBX hne hB => frozen_competitor_reflect_at hframe hrun hnc hsvc hcatch
      hnr hf hm hs₀ hz hdesignated hactual hPs hcp hcall hti hpay hparent hy hc hes hhigh
      (hlo.trans hib) hXt hrootX hBX hne hB)
    (fun X hXt hXv => (viableHead_iff hframe hrun hnc hf hs₀ hz hcp hti hy hc hes hhigh hib hXt
      (hPhi.viableHeads_subset hXv)).1 hXv) hstartX hXQ hne hanchorX hC

include hframe hrun hnc hsvc hawake hf hcatch hnr hm hs₀ hz hdesignated hactual hPs hcp hcall hti
  hpay hpayload hparent hy hc hes hhigh hib hPv hK in
/-- The voter takes the proposal at its parent and has no eligible child beyond it. -/
private theorem proposal_stop_before
    (hdeadline : tr.time i = sp.ts (s + 1 : Nat) + sp.Δ)
    (hrootQ : Anc (tr.HonestBlocksAt H) ell.frame.F d.head) :
    (P ∈ {B | B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)) ∧
        B.parent = some d.head.root ∧ AC.headEligible sp ell.frame (tr.time i)
          (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s B} ∧
      ∀ B ∈ {B | B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)) ∧
        B.parent = some d.head.root ∧ AC.headEligible sp ell.frame (tr.time i)
          (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s B}, B = P) ∧
    ¬ ∃ C, AC.IsBest sp
      (AC.headScore sp ell.frame (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s)
      {B | B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)) ∧
        B.parent = some P.root ∧ AC.headEligible sp ell.frame (tr.time i)
          (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s B} C := by
  have hri := (Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo (hrun.time_nonneg i)
  have hU := hri.localRun.coherent
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hz' := proposer_honest hrun hz hti
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc.1
  obtain ⟨hPhip, hsubp⟩ := Compose.Growing.frameIn_at hrun hnc hz' hcp
  have hslot : sp.slot (tr.time ip) = s + 1 := AC.proposal_slot (tr := tr.projAC) hti
  have hsi : sp.slot (tr.time i) = s + 1 :=
    (Compose.Growing.castAt_spec_at hrun hnc hy hc).2.1.symm.trans hes
  have hlo := hes ▸ (Compose.Growing.cast_time_at hrun hnc hy hc).1
  have hvQ := proposal_parent_viable_full_frame_at hrun hnc hz'
    hf (by linarith) hcp hcall (hti.trans (sp.slotTime_eq _).symm) hpay
  have hQt := hPhip.viableHeads_subset hvQ
  have hQy := AC.frame_mem_of_between sp hU hPhi hsub hPv.1.1
    (.single ⟨hsubp hQt, hsub hPv.1.1, hparent⟩) hrootQ
  have hvQy := (viableHead_iff hframe hrun hnc hf hs₀ hz hcp hti hy hc hes hhigh hib hQt hQy).2 hvQ
  have hng : ∀ B ∈ ell.frame.tree, B.parent ≠ none → B.root ≠ sp.genesisRoot := by
    intro B hB hpar hg
    obtain ⟨G, hG, hGr, hGp⟩ := AC.genesis_mem_of_call sp hri.localRun hy i ell hc'.1
    exact hpar (hU.1 (hsub hB) hG (hg.trans hGr.symm) ▸ hGp)
  have hv := proposal_views_agree_before_at hrun hnc hsvc hawake hcatch hnr hm hz
    hdesignated hactual hPs ⟨hcp, hcall, d, hpay⟩ hti hpayload hy hc hes hdeadline hPv.1.1 hib hK
  have hcore := AC.stop_core hri hy hc' hes hPs hparent
    (hactual.2.1 ▸ hrun.antitone hhigh hz) hng hPv
  change _ at hcore
  simp only [show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at hcore
  refine hcore fun B hB hBQ hBs => ?_
  exact old_child_ineligible_of_views hPhip hpay hslot hv.1 hv.2.1 hv.2.2 hsi hvQy
    (frozen_competitor_reflect_at hframe hrun hnc hsvc hcatch hnr hf hm hs₀ hz
      hdesignated hactual hPs hcp hcall hti hpay hparent hy hc hes hhigh (hlo.trans hib)
      hQt (hPhip.rooted.2 _ hQt) hBQ (fun he => by rw [he, hPs] at hBs; omega) hB) hB.1.1 hBQ hBs

include hframe hrun hnc hsvc hawake hf hcatch hnr hm hs₀ hz hdesignated hactual hPs hcp hcall hti
  hpay hpayload hparent hy hc hes hhigh hib hPv hK in
/-- Reaching the actual proposal-parent path determines the cast's head. -/
private theorem vote_head_eq_of_path
    {X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hstartX : ellp.frame.Anc d.start X) (hXQ : ellp.frame.Anc X d.head)
    (haX : ell.frame.Anc (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) X)
    (hXE : ell.frame.Anc X (AC.getHead sp e.readPoint ell.frame (tr.time i)
      (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
      (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s)) :
    e.msg.head = P.root := by
  by_cases hearly : tr.time i < sp.ts (s + 1 : Nat) + sp.Δ
  · exact Outcome.early_cast_head_eq_proposal hrun hnc hz hdesignated hactual hPs
      (by omega) hy hc hes hearly
  have hdeadline := le_antisymm hhigh (not_lt.mp hearly)
  have hz' := proposer_honest hrun hz hti
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc.1
  obtain ⟨hPhip, hsubp⟩ := Compose.Growing.frameIn_at hrun hnc hz' hcp
  have hrootQ : Anc (tr.HonestBlocksAt H) ell.frame.F d.head :=
    (Anc.mono hsub ((AC.fcRoot_anc_getAnchor hPhi e.readPoint (tr.time i)).trans haX)).trans
      (hXQ.mono hsubp)
  obtain ⟨hstepP, hstopP⟩ := proposal_stop_before hframe hrun hnc hsvc hawake hf hcatch hnr hm
      hs₀ hz hdesignated hactual hPs hcp hcall hti hpay hpayload hparent hy hc hes hhigh hib hPv hK
      hdeadline hrootQ
  have heq := getHead_eq_of_proposal_path hPhip hsubp hPhi hsub
    (AC.proposal_slot (tr := tr.projAC) hti) (proposal_walk_end_at hrun hnc hz' hcp hpay)
    (fun _ _ => proposal_suffix_before hframe hrun hnc hsvc hawake hf hcatch hnr hm hs₀ hz
      hdesignated hactual hPs hcp hcall hti hpay hpayload hparent hy hc hes hhigh hib hPv hK
      hdeadline)
    hstepP hstopP hstartX hXQ haX hXE
  have hspec := AC.castAt_head_of_viable
    (Compose.Growing.acRun_upTo hrun hnc (hrun.time_nonneg i)).localRun hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) (hes ▸ ⟨P, hPv⟩)
  change e.msg.head = _ at hspec
  simp only [hes, show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at hspec
  exact hspec.trans (congrArg Block.root heq)

end Path

/-- A deeper anchor already lies on the proposal path; a shallower one uses a prefix supplier. -/
theorem vote_head_eq_of_start_prefix_at {g ΔF b : Time} {s₀ s M : Nat}
    {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts (s + 1 : Nat) + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 2 * sp.Δ ≤ sp.ts s) (hs₀ : s₀ ≤ s + 1)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts (s + 1 : Nat) + sp.Δ))
    (hdesignated : z = proposer (s + 1))
    {k : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hactual : tr.ProposesAt z k P) (hPs : P.slot = s + 1)
    {ip : Nat} {ellp : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hcp : tr.projAC.CallAt z ip ellp) (hcall : ellp.call = .proposal)
    (hti : tr.time ip = sp.ts (s + 1 : Nat))
    (hpay : (AC.acProposal sp (tr.projAC.state z ip) ellp.frame (tr.time ip)).2 = some (d, pay))
    (hpayload : P.acPayload = pay) (hparent : P.parent = some d.head.root)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hhigh : tr.time i ≤ sp.ts (s + 1 : Nat) + sp.Δ) (hib : tr.time i ≤ b)
    (hPv : P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
    (haP : Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) P)
    (hprefix : ell.frame.Anc (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) d.start →
      ell.frame.Anc d.start (AC.getHead sp e.readPoint ell.frame (tr.time i)
        (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
        (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s))
    (hK : CommitteeHalfUpTo tr H K g b) : e.msg.head = P.root := by
  have hz' := proposer_honest hrun hz hti
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc.1
  obtain ⟨hPhip, hsubp⟩ := Compose.Growing.frameIn_at hrun hnc hz' hcp
  rcases anchor_on_proposal_path (Compose.Growing.honestBlocksAt_coherent hrun hnc) hPhip hsubp
      hPhi hsub (proposal_walk_end_at hrun hnc hz' hcp hpay) hPv.1.1 hparent haP hprefix with
    he | ⟨X, hSX, hXQ, haX, hXE⟩
  · exact vote_head_eq_of_anchor_eq_at hrun hnc hy hc (hPs.trans hes.symm) hPv.1.1 he
  · exact vote_head_eq_of_path hframe hrun hnc hsvc hawake hf hcatch hnr hm hs₀ hz
      hdesignated hactual hPs hcp hcall hti hpay hpayload hparent hy hc hes hhigh hib hPv hK
      hSX hXQ haX hXE

end Consensus.Goldilocks.Healing.Growing.Shadow

end
