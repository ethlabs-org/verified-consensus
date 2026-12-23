module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesRelay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ETimeOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Agree
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.CallLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AcquireClient
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.EarlyWitness

public section

/-! # Proposal and voter views on the voter's read prefix

The view comparison uses the finite service. The proposer is honest through
the vote deadline and the voter at its cast; no static healing invariant is reconstructed.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
variable {hold : Time}

set_option linter.unusedVariables false in
/-- Finite proposal/vote view agreement, with honesty at the two observation cuts. -/
theorem proposal_views_agree_before_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time}
    (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {s : Nat} (hm : gbar g + 2 * sp.Δ ≤ sp.ts s)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts (s + 1 : Nat) + sp.Δ))
    (hdesignated : z = proposer (s + 1))
    {k : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (_hactual : tr.ProposesAt z k P) (hPs : P.slot = s + 1)
    {ip : Nat} {ellp : ACLabel (goldilocksNode sp)} {pay : Payload sp.n}
    (hp : AC.ProposalAt tr.projAC z ip ellp pay) (hti : tr.time ip = sp.ts (s + 1 : Nat))
    (hpay : P.acPayload = pay)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {elly : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y j elly e) (hes : e.msg.slot = s + 1)
    (hdeadline : tr.time j = sp.ts (s + 1 : Nat) + sp.Δ)
    (hP : P ∈ elly.frame.tree) (hjb : tr.time j ≤ b) (hK : CommitteeHalfUpTo tr H K g b) :
    AC.equivocators (AC.View.ofLists pay).votes =
        AC.equivocators (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)).votes ∧
      AC.voters (AC.View.ofLists pay).votes =
        AC.voters (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)).votes ∧
      ∀ X ∈ ellp.frame.tree, X ∈ elly.frame.tree →
        AC.supporters ellp.frame (AC.View.ofLists pay) s X =
          AC.supporters elly.frame (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)) s X := by
  have hΔ := sp.toParams.hΔ
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hts := AC.ts_succ (sp := sp) s
  have hzip : z ∈ H (tr.time ip) := hrun.antitone (by linarith) hz
  have hnrs {x : Fin sp.n} {q : Nat} (hx : x ∈ H (tr.time q)) (r) (hr : r ≤ q)
      (hrs : tr.RestartAt x r) : tr.time r ≤ gbar g :=
    hnr x r (hrun.antitone (hrun.time_mono hr) hx) hrs
  refine AC.Growing.view_agree hac
    (hrun.antitone (max_le (show tr.time ip ≤ _ by linarith) hdeadline.le) hz)
    hy hdesignated hp hti hc hes ⟨P, hP, hPs, hpay⟩ hdeadline
    (KernelProof.service_syncACAt hrun hsvc (by linarith [AC.le_gbar g])) ?_ ?_
  · intro B hB _ hstamp hFB
    have hr := (hac.upTo (hrun.time_nonneg j)).localRun
    rw [AC.readPoint_blockStamp_eq hr hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)] at hstamp
    obtain ⟨hPhiP, hsubP⟩ := Compose.Growing.frameIn_at hrun hnc hzip hp.1
    have hBU := (Compose.Growing.frameIn_at hrun hnc hy hc.1).2 hB
    rcases Healing.stamp_origin hr hy j elly ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc.1⟩) B hB with
        hg | ⟨q, hqj, ellq, hq, hBq, hsq⟩
    · obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_call sp
        (hac.upTo (hrun.time_nonneg ip)).localRun hzip ip ellp
        ((Trace.upTo_callAt _).mpr ⟨le_rfl, hp.1⟩)
      obtain rfl : B = G := hac.localRun.coherent.1 hBU hGU (hg.trans hGr.symm)
      rcases Relation.ReflTransGen.cases_tail hFB with he | ⟨C, _, hpar⟩
      · exact he ▸ hPhiP.rooted.1
      · exact (Option.some_ne_none _ (hpar.2.2.symm.trans hGp)).elim
    have hqt : tr.time q < sp.ts s + 3 * sp.Δ := by
      have ht : tr.time q < AC.freeze sp (s + 1) := AC.etime_of_lt_of.1 (hsq ▸ hstamp)
      simpa only [AC.freeze, show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] using ht
    exact frame_relay_before_at hrun hnc hsvc hcatch (hrun.antitone (hrun.time_mono hqj) hy) hzip
      (hnrs hzip) ((Trace.upTo_callAt _).mp hq).2 hp.1 hBq (by linarith) (by linarith) hFB
  · intro v hv B hB hBr hFB
    exact frame_relay_before_at hrun hnc hsvc hcatch hzip hy (hnrs hy) hp.1 hc.1 hB
      (by linarith) (by linarith) hFB

end Consensus.Goldilocks.Healing.Growing

namespace Consensus.Goldilocks.Healing.Growing.Shadow

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- A viable head transfers between the frames of two calls inside the window whenever the
receiving frame holds it. -/
theorem viableHead_transfer_call_at {lo hi : Time} {M : Nat}
    {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {x w : Fin sp.n} {j q : Nat}
    {ellx ellw : ACLabel (goldilocksNode sp)} {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hx : x ∈ H (tr.time j)) (hw : w ∈ H (tr.time q))
    {b : Time} (hf : CertsAgree tr H b) (hjb : tr.time j ≤ b)
    (hjl : lo ≤ tr.time j) (hjh : tr.time j ≤ hi) (hql : lo ≤ tr.time q) (hqh : tr.time q ≤ hi)
    (hcx : tr.projAC.CallAt x j ellx) (hcw : tr.projAC.CallAt w q ellw)
    (hv : W ∈ ellw.frame.viableHeads) (hW : W ∈ ellx.frame.tree) :
    W ∈ ellx.frame.viableHeads := by
  have hwit := early_witness_viable hrun hframe hw hql hqh hcw hv
  rw [Compose.Growing.frame_of_projAC_at hrun hw hcw, Node.frame_eq,
    Store.toFrame_viableHeads] at hv
  rw [Compose.Growing.frame_of_projAC_at hrun hx hcx, Node.frame_eq] at hW ⊢
  rw [Store.toFrame_viableHeads]
  exact ⟨hW.1, hW.2, ((Healing.windowWitness_of_frameWindow hrun hnc (hframe.mono le_rfl hjh) hf hjb
    hw hv.1 hwit).held x j hx hjl le_rfl hW.1).2⟩

end Consensus.Goldilocks.Healing.Growing.Shadow

end
