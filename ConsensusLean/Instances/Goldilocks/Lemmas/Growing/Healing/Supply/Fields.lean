module
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksBridge
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHigherReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksHealing
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.GoldilocksBridge
import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowReportOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ReportFollow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Window.ProposalViable
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.HealingGrid
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CommitteeFaults

public section

/-! # Goldilocks healing field bodies

Proofs of `ACHealing` fields at the committee-start Goldilocks run interface
`goldilocksRunInterface`, each with exactly the field's statement:

* `reportAt_iff_toFGAt`: an actual report of a node honest at it is an AC `ac_to_fg` call of the
  AC projection;
* `goldilocks_proposal_height`: the `proposal_height` field;
* `committeeHalf_of_committeeFaults`: the committee half bound at the run's slot committees, from
  the committee fault bound with `βK ≤ 1/2` and collision freedom;
* `goldilocks_report_follow`: the `report_follow` field with report delay `G` and
  `follow = 3 + (G + 3) / 4`;
* `goldilocks_ac_healing`: the assembled canonical committee-start healing witness,
  assuming `follow ≤ sp.toParams.δt`; this supplies healing, not `ACCorrectLocal` or the endpoint.
-/

namespace Consensus.Goldilocks.Generic

open AC (ACParams Payload gbar)
open Healing.Growing (HZ IsReset)
open ProtocolBlocks (onBlock_σ hmax_pred_le_of_isViable hj_lt_of_isViable)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {sign : Fin sp.n → Time → Bool} {G : Nat}

/-- An actual report of a node honest at it is an `ac_to_fg` call of the AC projection. -/
theorem reportAt_iff_toFGAt {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n}
    {i : Nat} (hy : y ∈ H (tr.time i)) {R : AC.Blk sp.n (List (FG.Att sp.n))} :
    ReportAt tr y i R ↔ ∃ ℓ, AC.ToFGAt tr.projAC y i ℓ R :=
  reportAt_iff_toFGAtWith hrun hy

/-- **The `proposal_height` field** at the Goldilocks run interface: an honest designated proposal
reaches the predecessor of its proposer's pre-proposal maximum height and exceeds its pre-proposal
justification height, when the certificates through its slot agree and one entry has one rule. Its
parent is viable in the proposer's store, and it carries that store's proposal attestations. -/
theorem goldilocks_proposal_height {cm : Time → Finset (Fin sp.n)}
    {lo hi : Time}
    {M u : Nat} {isTop : Prop} {J B : AC.Blk sp.n (List (FG.Att sp.n))} {z : Fin sp.n}
    {kB : Nat} (hrun : (goldilocksRunInterface sp sign).Run cm proposer dg H tr)
    (hnc : Compose.NoCollRun dg tr) (_hframe : FrameWindow tr H lo hi M isTop J)
    (hz : z ∈ H (sp.toParams.slotTime u)) (_hdes : z = proposer u) (hP : tr.ProposesAt z kB B)
    (hBs : B.slot = u) (_hlo : lo ≤ sp.toParams.slotTime u)
    (_hhi : sp.toParams.slotTime u ≤ hi)
    (hf : CertsAgree tr H (sp.toParams.slotTime u))
    (hse : SameEntry tr H (sp.toParams.slotTime u)) :
    (tr.state z kB).fg.hmax - 1 ≤ ((tr.state z (kB + 1)).fg.σ B.root).h ∧
      (tr.state z kB).fg.hj < ((tr.state z (kB + 1)).fg.σ B.root).h := by
  replace hrun := ((goldilocksRunInterface_run_iff cm).mp hrun).1
  have htime : tr.time kB = sp.toParams.slotTime u := hBs ▸ hP.2.2
  have hzk : z ∈ H (tr.time kB) := htime ▸ hz
  have ht := hrun.time_nonneg kB
  have h := (hrun.upTo ht).toLocalRun
  obtain ⟨hacc, -, hpost⟩ := Consensus.Goldilocks.Growing.LocalRun.accept_of_proposesAt
    hrun.toLocalRun hnc hrun.genesis_root_ok
    (fun y => Compose.requirements_from sp (hrun.vstart y)) hzk hP
  rcases Compose.blockCall_cases h hzk ((Trace.upTo_callAt tr).mpr ⟨le_rfl, hacc⟩) with hg |
    ⟨j, x, fgDue, rfl, hg, hpr, d, pay, hdp, hB, -, -, -, hfg⟩
  · exact absurd (show tr.pos kB = 0 from (hg.2.1 0 (List.length_pos_iff.2 hg.1)).2.2.2.1) hP.1.2
  obtain ⟨hc, ht1, hac⟩ := Healing.tick_proposal_call h hzk hg hpr
  replace hc := ((Trace.upTo_callAt tr).mp hc).2
  change tr.time (j + 1) = tr.time (j + 2) at ht1
  have hzi : z ∈ H (tr.time (j + 1)) := ht1 ▸ hzk
  -- the parent is viable in the store of the proposal call, which the block call reads
  have hv := Healing.Growing.proposal_parent_viable_full_frame_at hrun hnc hzi hf
    (ht1.trans htime).le (Compose.projAC_callAt.2 hc) rfl (ht1.trans htime) (d := d) (pay := pay)
    (by
      rw [Compose.Growing.projAC_state_at hrun hzi,
        ← Trace.upTo_state tr z fun q hq => hrun.time_mono (show q ≤ j + 2 by omega), hac, ht1]
      exact hdp)
  rw [(hrun.cutLaw z _ _ hc hzi).1, Node.frame_eq, Store.toFrame_viableHeads,
    ← (hrun.cutLaw z _ _ hc hzi).2.2.1, ← tr.state_succ_of_call hc] at hv
  obtain ⟨hDm, -, hDv⟩ := hv
  -- the block carries the store's proposal attestations for its parent
  rw [← hfg, RunTrace.upTo_state_of_le hrun.time_mono le_rfl] at hB
  obtain ⟨pr, hpar, hσ⟩ := onBlock_σ (hrun.cutLaw z _ _ hacc hzk).2.1
  obtain rfl : d.head.root = pr := Option.some.inj ((congrArg Block.parent hB).symm.trans hpar)
  rw [hpost] at hσ
  have hle : ∀ q < j + 2, tr.time q ≤ tr.time (j + 2) := fun _ hq => hrun.time_mono hq.le
  exact ⟨hmax_pred_le_of_isViable hDv hσ, hj_lt_of_isViable
    (Healing.Growing.fg_reachable_at hrun ht hle hzk) hDm hDv
    (hse.sameEntryAs (fun X hX => ⟨_, ht, htime.le, hle, hzk, hX⟩) hDm)
    (fun _ h => (congrArg (·.fgView.atts) hB).symm ▸ h) hσ⟩

/-- **The committee half bound from the committee fault bound** at the run's slot committees:
with `βK ≤ 1/2`, the committee fault bound leaves fewer than half of each slot committee from `ḡ`
by `b` faulty at every read time in `[0, b]` (`CommitteeHalfUpTo.of_faults`). The
committee facts, sizes and positivity are the run's, under collision freedom. No reset and no
other premise is read. -/
theorem committeeHalf_of_committeeFaults {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {g b : Time}
    (hβ : βK ≤ 1 / 2)
    (hrun : (goldilocksRunInterface sp sign).Run cm proposer dg H tr)
    (hnc : Compose.NoCollRun dg tr) (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g b) :
    Healing.Growing.CommitteeHalfUpTo tr H (dictOfTime sp cm) g b := by
  obtain ⟨-, hpos, -, hfacts, -⟩ := (goldilocksRunInterface_run_iff cm).mp hrun
  exact .of_faults (hfacts hnc) hpos hβ hcf

/-- **The `report_follow` field** at the Goldilocks run interface: after warmup the proposal is
reported by nodes honest at the delayed report deadline, and the same report is an ancestor of
later honest proposal heads (`Shadow.PU.Growing.proposal_report_follow_delayed_at`). -/
theorem goldilocks_report_follow {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    {hold : Time} {g ΔF b : Time}
    {s₀ N u M : Nat} {isTop : Prop} {J B : AC.Blk sp.n (List (FG.Att sp.n))} {z : Fin sp.n}
    {kB : Nat} (hgap : SignGapAt sp.toParams sign G 0) (hβ : βK ≤ 1 / 2)
    (hrun : (goldilocksRunInterface sp sign).Run cm proposer dg H tr)
    (hp : Premises tr H cm βK proposer dg (fun v => v.val) g ΔF b hold)
    (hframe : FrameWindow tr H (sp.toParams.slotTime s₀)
      (shiftDelay sp.toParams G (sp.toParams.slotTime N + 2 * sp.toParams.Δ)) M isTop J)
    (hm : gbar g + 4 * sp.toParams.Δ + 4 * (sp.k : Time) * sp.toParams.Δ ≤
      sp.toParams.slotTime s₀) (hwarm : s₀ + sp.k ≤ u)
    (hN : u + 1 ≤ N)
    (hmb : shiftDelay sp.toParams G (sp.toParams.slotTime N + 2 * sp.toParams.Δ) ≤ b)
    (hB : HonestProposal tr H proposer u z kB B) :
    ∀ y, y ∈ H (shiftDelay sp.toParams G (sp.toParams.slotTime (u + 1) + 2 * sp.toParams.Δ)) →
      ∃ i R, y ∈ H (tr.time i) ∧ ReportAt tr y i R ∧ sp.toParams.slotTime u ≤ tr.time i ∧
        tr.time i ≤ shiftDelay sp.toParams G (sp.toParams.slotTime (u + 1) + 2 * sp.toParams.Δ) ∧
        Anc (tr.HonestBlocksAt H) B R ∧
        ∀ x, u + (3 + (G + 3) / 4) ≤ x → x ≤ N → ∀ w c d, w ∈ H (tr.time c) →
          ProposalHeadAt tr w c d → tr.time c = sp.toParams.slotTime x →
          Anc (tr.HonestBlocksAt H) R d.head := by
  obtain ⟨hr, -, -, -, hcal⟩ := (goldilocksRunInterface_run_iff cm).mp hrun
  have hK := committeeHalf_of_committeeFaults hβ hrun hp.noColl hp.committee
  intro y hy
  have hts (s : Nat) : sp.toParams.slotTime s = sp.ts s := by
    rw [sp.slotTime_eq]
    rfl
  obtain ⟨hz, hdes, hP, hPs⟩ := hB
  rw [hts] at hz hm
  have hkΔ : 0 ≤ 4 * (sp.k : Time) * sp.Δ :=
    mul_nonneg (by positivity) sp.toParams.hΔ.le
  have hslow : gbar g ≤ sp.ts ((s₀ : Int) - sp.k) := by
    simp only [ACParams.ts] at hm ⊢
    linarith [sp.toParams.hΔ]
  rw [ProtocolBlocks.shiftDelay_eq_add, hts] at hy
  rw [hts, hts] at hframe
  rw [hts] at hmb
  have hmax : max (sp.ts N + 2 * sp.Δ)
      (sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ) ≤
      shiftDelay sp.toParams G (sp.ts N + 2 * sp.Δ) := by
    rw [ProtocolBlocks.shiftDelay_eq_add]
    have hG : 0 ≤ (G : Time) * sp.Δ := mul_nonneg (by positivity) sp.toParams.hΔ.le
    have hmono := sp.toParams.slotTime_strictMono.monotone hN
    rw [hts, hts] at hmono
    exact max_le (by linarith) (by linarith)
  have ht₀ : 0 ≤ sp.ts (u + 1 : Nat) + 2 * sp.Δ := by
    have hΔ := sp.toParams.hΔ
    simp only [ACParams.ts]
    positivity
  obtain ⟨i, ell, R, hyi, hto, hlo, hhi, hPR, hheads⟩ :=
    Shadow.PU.Growing.proposal_report_follow_delayed_at (hframe.mono le_rfl hmax) hr hp.noColl
      ⟨hp.sync.message, hp.sync.block, hp.sync.relay⟩
      hp.awake hp.quorum.agree
      hp.catchUp hp.noRestart (by linarith) hslow hwarm hN (hmax.trans hmb) hz hdes hP hPs
      hcal hgap ht₀ hy hK
  refine ⟨i, R, hyi, (reportAt_iff_toFGAt hr hyi).mpr ⟨ell, hto⟩, (hts u).symm ▸ hlo,
    by rw [ProtocolBlocks.shiftDelay_eq_add, hts]; exact hhi, hPR, ?_⟩
  intro x hx hxN w c d hw ⟨ℓ, pay, hc, hcall, hd⟩ htc
  exact hheads x (by omega) hxN w c ℓ hw (Compose.projAC_callAt.mpr hc) hcall
    (htc.trans (hts x)) d pay
    (by rw [Compose.Growing.projAC_state_at hr hw]; exact hd)

/-- The Goldilocks healing witness, with the committee-start run interface and the exact
warmup, follow, drain and joined stored-fast-lock origin equations. -/
theorem goldilocks_ac_healing {Rg : Nat} (hgap : SignGapAt sp.toParams sign G 0)
    (hδ : 3 + (G + 3) / 4 ≤ sp.toParams.δt) :
    goldilocksACHealing sp sign G Rg := by
  let O : ACHealing (goldilocksNode sp) (fun v => v.val)
      (goldilocksRunInterface sp sign) ((Rg : Time) * sp.Δ) :=
    { warmup := sp.k
      follow := 3 + (G + 3) / 4
      reportDelay := G
      drain := 2 * sp.k + 5
      ResetAdmissible := ResetInBudget sp.toParams sp.deepDepth (2 * sp.k + 5)
      follow_le := fun _ _ => hδ
      report_in_frame := goldilocks_report_in_frame
      proposal_height := goldilocks_proposal_height
      report_follow := goldilocks_report_follow hgap
      heal_after_reset := goldilocks_heal_after_reset }
  exact ⟨goldilocksRunInterface sp sign, O, goldilocksRunInterface_data,
    rfl, rfl, rfl, rfl, rfl⟩

end Consensus.Goldilocks.Generic

end
