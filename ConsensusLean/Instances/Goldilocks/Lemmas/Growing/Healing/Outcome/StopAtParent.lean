module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Floor
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Frames
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.SuffixBest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.MemberTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.ProposalMembers
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.StopCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.ParentStop
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore

public section

/-! # Parent viability at an honest cast under growing faults -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {fgHold : Time}

open Regimes.Growing (hold)

/-- At the proposal parent the actual proposal is the unique eligible child, and has no
eligible child itself: view agreement preserves an old child's lack of a strict majority, once
the two distinct viable children put their parent among the voter's viable heads. Each reader is
honest only at its own observation. -/
theorem reset_stop_at_parent_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK fgHold)
    {p y : Fin sp.n} {k i j s : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hpH : p ∈ H (sp.ts (s + 1 : Nat) + hold sp))
    (hdesignated : p = proposer (s + 1)) (hactual : tr.ProposesAt p k P)
    (hPs : P.slot = s + 1) (hR : drainTime sp a ≤ sp.ts (s + 1 : Nat))
    {ellp elly : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ellp) (hcall : ellp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ellp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts (s + 1 : Nat)) (hpay : P.acPayload = pay)
    (hPQ : P.parent = some d.head.root)
    (hy : y ∈ H (tr.time j)) {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j elly e) (hes : e.msg.slot = s + 1)
    (hdeadline : tr.time j = sp.ts (s + 1 : Nat) + sp.Δ)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    (hPv : P ∈ elly.frame.viableTree (AC.voterBlockTree sp e.readPoint elly.frame (s + 1)))
    (hg : AC.gbar g ≤ sp.ts s)
    (hgi : AC.gbar g + 2 * sp.Δ ≤ tr.time i)
    (hgj : AC.gbar g + 2 * sp.Δ ≤ tr.time j)
    (hjoi : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + sp.Δ ≤ tr.time i)
    (hjoj : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + sp.Δ ≤ tr.time j)
    (hQt : d.head ∈ ellp.frame.tree) (hQv : d.head ∈ ellp.frame.viableHeads) :
    (P ∈ {B | B ∈ elly.frame.viableTree (AC.voterBlockTree sp e.readPoint elly.frame (s + 1)) ∧
        B.parent = some d.head.root ∧ AC.headEligible sp elly.frame (tr.time j)
          (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)) s B} ∧
      ∀ B ∈ {B | B ∈ elly.frame.viableTree
          (AC.voterBlockTree sp e.readPoint elly.frame (s + 1)) ∧
        B.parent = some d.head.root ∧ AC.headEligible sp elly.frame (tr.time j)
          (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)) s B}, B = P) ∧
    ¬ ∃ C, AC.IsBest sp (AC.headScore sp elly.frame
      (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)) s)
      {B | B ∈ elly.frame.viableTree (AC.voterBlockTree sp e.readPoint elly.frame (s + 1)) ∧
        B.parent = some P.root ∧ AC.headEligible sp elly.frame (tr.time j)
          (AC.mergedVoteView sp e.readPoint elly.frame (s + 1)) s B} C := by
  have hpI : p ∈ H (tr.time i) := hp.run.antitone
    (hti.trans_le (le_add_of_nonneg_right sp.toParams.hΔ.le)) hpH
  have hri := (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl).upTo
    (hp.run.time_nonneg j)
  have hU := hri.localRun.coherent
  have hcy' := AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩
  have hsj : sp.slot (tr.time j) = s + 1 :=
    (Compose.Growing.castAt_spec_at hp.run hp.noColl hy hcy).2.1.symm.trans hes
  have hPsi := Outcome.frame_realized hp.run hy hcy.1
  have hPsiU := Outcome.frame_tree_subset hp.run hy hcy.1
  have hng : ∀ B ∈ elly.frame.tree, B.parent ≠ none → B.root ≠ sp.genesisRoot := by
    intro B hB hpar hg
    obtain ⟨G, hG, hGr, hGp⟩ := AC.genesis_mem_of_call sp hri.localRun hy j elly hcy'.1
    exact hpar (hU.1 (hPsiU hB) hG (hg.trans hGr.symm) ▸ hGp)
  have hcore := AC.stop_core hri hy hcy' hes hPs hPQ
    (hactual.2.1 ▸ hp.run.antitone hdeadline.le hpH) hng hPv
  change _ at hcore
  simp only [show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at hcore
  refine hcore fun B hB hBQ hBs => ?_
  have hBP : B ≠ P := by rintro rfl; omega
  have hQvy : d.head ∈ elly.frame.viableHeads := by
    obtain ⟨hQy, -⟩ := parent_mem_frame_of_children hU hPsi hPsiU
      (Outcome.frame_tree_subset hp.run hpI hci hQt) hPQ hBQ hBP
      hPv.1.1 (hPsi.rooted.2 P hPv.1.1) hB.1.1 (hPsi.rooted.2 B hB.1.1)
    rw [Outcome.frame_of_call hp.run hy hcy.1] at hQy ⊢
    exact ⟨hQy.1, hQy.2, hp.reset_vote_viable_above_old_or_covered_at hy hR hcy hes hjb hQy.1
      (fun x r l O ho ht _ => hp.reset_proposal_passes_at hpI hR hci hcall hd hti hib O
        ⟨x, r, l, ho, ht⟩)
      fun hc C t hC ht => hp.reset_proposal_passes_member_before_at hc hpI hR hci hcall hd hti hib
        (hp.member_before_proposal_of_cast_deadline_at hti hdeadline.le hC ht) ht⟩
  obtain ⟨heq, hvot, hsup⟩ := hp.reset_views_agree_at hpH hdesignated hactual hPs
    hci hcall hd hti hpay hy hcy hes hdeadline hib hjb hPv.1.1 hg hgi hgj hjoi hjoj
  exact old_child_ineligible_of_views (Outcome.frame_realized hp.run hpI hci) hd
    (AC.proposal_slot (tr := tr.projAC) hti) heq hvot hsup hsj hQvy
    (hp.reset_competitor_reflect_at hpH hdesignated hactual hPs hci hti hy hcy
      hes hib hgi hjoi hQt hPQ .refl hBP hQv hBQ hB) hB.1.1 hBQ hBs

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
