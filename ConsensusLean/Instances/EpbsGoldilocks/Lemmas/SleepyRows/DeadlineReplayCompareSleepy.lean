module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastMemSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineReplaySleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineViableSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastWitnessSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOldTreeSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineScoreSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineSplitsSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOlderReadySleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlinePtcSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NoEarlyOptimistic
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOlderEvents
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net

/-! # The Sleepy supplier of the deadline replay comparisons

`DeadlineReplayCompare` for the Sleepy read path, conjunct by conjunct: the live locks below the
proposal (`deadline_castLiveBelow_sleepy`), the prefix callbacks from the cover of the checkpoint
(`deadline_prefix_of_nodeCover`), which is the proposer's anchor (`deadline_anchorCover_sleepy`) or
the start (`deadline_cover_of_carry`), whichever is higher, the FULL and EMPTY
split comparisons (`deadlineSplits_sleepy`), the older split readiness
(`deadlineOlderReady_sleepy`) and the PTC comparisons (`deadlinePtc_sleepy`). The inputs are the
compatibility of the events before a deadline cast with the proposal (`DeadlineEventsCompatible`);
no confirmation of a proposal's slot precedes the proposal (`no_early_optimistic`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

open Goldilocks in
/-- **The Sleepy supplier of `DeadlineReplayCompare`.** -/
theorem deadlineReplayCompare_sleepy (hP : DeadlineEventsCompatible ep V) :
    SleepyDeadlineFamily ep V DeadlineReplayCompare := by
  have mem := deadlineCastMem_sleepy_of_compatible hP
  have oldTree := deadlineOldTree_sleepy mem
  have score := deadlineScoreAgree_sleepy mem oldTree
  have viable := deadlineViable_sleepy mem hP
  refine sleepyDeadlineFamily_iff.mpr fun {r st i Q} hB => ⟨fun {y j q h k p} hc hp
    A ap aq dp dq hA hCS hPL hCL hKeep hPd hQd => ?_⟩
  have hrun := hB.run
  have ⟨hv, hnc⟩ := hrun.clean
  have hQ := hB.honest
  have hMem := deadlineCastMem_iff.mp (sleepyDeadlineFamily_iff.mp mem hB) hc
  have hPj := deadlineEventsCompatible_iff.mp hP hB hc
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hc.tally hc.emits
  obtain ⟨hLower, -, hslA, -, -, -, -, -, -, -, -, -, hRecA, -⟩ := castState_iff.mp hCS
  have hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q := by
    rw [← hslA, hc.slot]
    exact uniqueProposal_of_castReceipts (j := j + 1) hv hQ hjl (honestAt_of_le hjt.le hc.honest)
      (hjt.trans hc.time).le hRecA hMem
  obtain ⟨-, hTip, hQV⟩ := (sleepyDeadlineFamily_iff.mp viable hB).at_cast hc hp
  -- the replay starts at the higher of the proposer's anchor and the start
  obtain ⟨c, hcs, hapc, hcT, hcQ, hsc⟩ := deadline_checkpoint_sleepy hB hp hPd y j hTip
  have hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (∃ C ∈ p.frame.tree, C.root = c.root ∧ p.frame.Anc C X) → X ∈ q.frame.viableHeads →
      X ∈ p.frame.viableHeads := fun X hX _ hC =>
    deadline_sharedViable_sleepy hB hp hc X hX _ (hsc X hX hC)
  have hσ : st.slot ≤ k := by have := hB.after; have := hp.slot; omega
  obtain ⟨hR2, hR3, hR4⟩ := deadline_prefix_of_nodeCover hv hnc hc.tally hc.emits hc.honest hcQ hA
    hQd (deadline_cast_frame_ok hv hc.tally hc.emits) (cast_frame_bound hv hc.tally hc.emits) hQu
    hQV (deadline_full_line_ready_sleepy hB hc hMem A hLower.2.2.1 hLower.2.2.2) (by
      rcases hcs with rfl | rfl
      · exact deadline_anchorCover_sleepy hB hp hPd hc hA hCS fun hx hv' hj' =>
          no_early_optimistic hrun hQ (proposed_slot_pos hB.proposed) hB.after.le
            (hp.slot ▸ hx) hv' hj'
      · exact fun hsq => deadline_cover_of_carry hrun hB.service hσ hc.tally hc.emits
          (hc.slot.trans hp.slot) hc.honest hsq
          fun a e ha has => hrun.start_le_vote hB.service ha (has ▸ hσ))
  obtain ⟨hR5, hR7⟩ := deadlineSplits_sleepy hB (sleepyDeadlineFamily_iff.mp oldTree hB)
    (sleepyDeadlineFamily_iff.mp score hB) hc hp hMem hQV hA hCS hKeep hPd hQd hapc hViable
  obtain ⟨hR8, hR9⟩ := deadlinePtc_sleepy hB hp.slot hc hCS hPL
  refine ⟨deadline_castLiveBelow_sleepy hB hc hMem hPj hCL, c, hapc, hcT, hViable, hR2, hR3, hR4,
    fun C D hC hD hCD h1 h2 h3 h4 _ => hR5 C D hC hD hCD h1 h2 h3 h4,
    fun C D hC _ _ _ _ _ _ hG => ?_, hR7, hR8, hR9⟩
  have hR6 := deadlineOlderReady_sleepy hB hp.slot hc hC hG
  unfold proposerRead at hR6
  rw [hp.slot] at hR6
  exact hR6

end Consensus.EpbsGoldilocks

end
