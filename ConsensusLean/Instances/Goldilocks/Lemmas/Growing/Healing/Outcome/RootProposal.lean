module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.RootBound
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.MemberTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.ProposalMembers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.SuffixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewAgree
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkEnd
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance

public section

/-! # An honest cast's root lies below the actual post-drain proposal -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)
open Regimes.Growing (hold)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {fgHold : Time}

/-- Actual bounded proposal and cast evidence bound the voter root by the proposal. -/
theorem reset_vote_root_below_proposal_at [sp.toParams.fg.StockRule] {cm : Time → Finset (Fin sp.n)}
    {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK fgHold)
    {p : Fin sp.n} {k u : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hpH : p ∈ H (sp.ts u + hold sp))
    (hactual : tr.ProposesAt p k P) (hPs : P.slot = u)
    (hR : drainTime sp a ≤ sp.ts u) {i : Nat}
    {ellp : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ellp) (hcall : ellp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ellp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts u) (hib : tr.time i ≤ b) (hPQ : P.parent = some d.head.root)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {elly : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hcy : AC.CastAt tr.projAC y j elly e)
    (hes : e.msg.slot = u) (hjb : tr.time j ≤ b) :
    Anc (tr.HonestBlocksAt H) elly.frame.F P := by
  have hpi : p ∈ H (tr.time i) := hp.run.antitone (by
    rw [hti]
    exact le_add_of_nonneg_right sp.toParams.hΔ.le) hpH
  have hac := Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl
  have hci' := (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hci⟩
  obtain ⟨hPhi, _⟩ := AC.frameIn_of_callAt (hac.localRun.upTo (hp.run.time_nonneg i)) hpi hci'
  obtain ⟨hst, hsQ⟩ := Compose.acProposal_start_anc_head hPhi hd
  have hsub := Outcome.frame_tree_subset hp.run hpi hci
  have hQU := hsub (Compose.mem_of_anc_left hsQ hst)
  have hk : tr.time k = sp.ts u := by
    simpa only [sp.slotTime_eq, hPs, ACParams.ts] using hactual.2.2
  have hpk : p ∈ H (tr.time k) := hp.run.antitone (by
    rw [hk]
    exact le_add_of_nonneg_right sp.toParams.hΔ.le) hpH
  have hactual' : (tr.upTo (tr.time k)).ProposesAt p k P := by
    rcases hactual with ⟨⟨⟨acc, hacc⟩, hpos⟩, hprop, htime⟩
    exact ⟨⟨⟨acc, (Trace.upTo_callAt tr).mpr ⟨le_rfl, hacc⟩⟩, hpos⟩, hprop, htime⟩
  have hacc' := Compose.proposal_accepted (hp.run.upTo (hp.run.time_nonneg k))
    (hp.noColl.upTo _) hpk hactual'
  have hacc := ((Trace.upTo_callAt tr).mp hacc').2
  have hPU : P ∈ tr.HonestBlocksAt H := by
    refine ⟨p, k + 1, tr.time k, hp.run.time_nonneg k,
      (fun q hq => hp.run.time_mono (by omega)), hpk, ?_⟩
    rw [tr.state_succ_of_call hacc,
      (Store.tree_grows _ _ _ _ (fg_reachable_at hp.run (hp.run.time_nonneg k)
        (fun q hq => hp.run.time_mono hq.le) hpk)).1 P _ (hp.run.cutLaw p k _ hacc hpk).2.1]
    exact Set.mem_insert _ _
  have hjupper : tr.time j ≤ sp.ts u + sp.Δ := by
    have hr := hac.localRun.upTo (hp.run.time_nonneg j)
    have hcy' := AC.upTo_castAt.mpr (And.intro le_rfl hcy)
    have hsl := (AC.castAt_specU hr.toU hy hcy').2.1
    change e.msg.slot = sp.slot (tr.time j) at hsl
    have ht := AC.vote_time_leU hr.toU hy ⟨elly, hcy'⟩
    change tr.time j ≤ sp.ts (sp.slot (tr.time j)) + sp.Δ at ht
    simpa only [← hsl, hes] using ht
  rw [Outcome.frame_of_call hp.run hy hcy.1]
  exact hp.reset_vote_finality_below_bound_at hR hPU
    (fun x r l O ho hrt _ =>
      (hp.reset_proposal_passes_at hpi hR hci hcall hd hti hib O ⟨x, r, l, ho, hrt⟩).trans
        (.single ⟨hQU, hPU, hPQ⟩))
    (fun hc C s hC hs =>
      (hp.reset_proposal_passes_member_before_at hc hpi hR hci hcall hd hti hib
        (hp.member_before_proposal_of_cast_deadline_at hti hjupper hC hs) hs).trans
          (.single ⟨hQU, hPU, hPQ⟩)) hy hcy hes hjb

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
