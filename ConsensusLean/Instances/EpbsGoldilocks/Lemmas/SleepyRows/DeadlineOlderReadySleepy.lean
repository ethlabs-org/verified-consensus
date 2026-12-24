module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.OlderEventDomainSleepy

/-! # The deadline replay's older-split readiness on the Sleepy path (R6)

The sixth conjunct of `DeadlineReplayCompare` for a Sleepy run served through its horizon: an
older split `C` (slot below `k`) of the cast frame passing `OlderFullWins` has its payload ready
at the proposal's read. This is the healthy `olderReady_of_warm` with the caster's honest view
majority (`deadlineView_certificate_emitted`, `nextSlot_view_certificate` keeping the emissions,
with `nextSlot_participant_margin`'s look-ahead fault charge) in place of `CommitteeHonestHalf`,
which charges faults at the horizon. The gate's FULL majority meets the honest majority, so a
participant holding a single emitted ballot counts for `⟨C, FULL⟩`; that ballot's payload was
sampled by its cast (`payloadSample_of_emittedFull_honestCut`) and relayed to the proposer
(`proposalRead_ready_sharp_of_service`). The majority counts held ballots, which need no
resolution in the cast frame, so no floor below the predecessor HEADs is assumed. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

open Classical in
/-- **R6 of the Sleepy deadline replay.** At an honest deadline cast of the slot of a held proposal
`Q`, an older split `C` of the cast frame (slot below `k`) passing `OlderFullWins` has its payload
ready at the proposal's read (the sixth conjunct of `DeadlineReplayCompare`). -/
theorem deadlineOlderReady_sleepy {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hP : SleepyProposal r s₀ i Q) (hk : Q.slot = k + 1) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)} (hc : DeadlineCast r Q y j q h)
    {C : Beacon (Fintype.card V)} (hC : C ∈ q.frame.tree)
    (hG : OlderFullWins q.frame q.heads C) :
    ReadyPayload C (proposerRead r i Q).node.ac.holds (proposerRead r i Q).node.ac.sampled id := by
  have hrun := hP.run
  have ⟨hv, hnc⟩ := hrun.clean
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hq, hh, hs, ht, hy, -⟩ := hc
  obtain rfl := emitted_signer_key hv hq hh
  have hhs : h.slot = k + 1 := hs.trans hk
  have hσ : s₀.slot ≤ k := by have := hP.after; omega
  obtain ⟨⟨-, hjl, -⟩, hjt, hlo, -⟩ := head_cast_sends hv hq hh
  have hyj : r.2.point.HonestAt (r.2.key h.signer) (evtTime r j) := hjt ▸ hy
  have hjh := (evtTime_bounds hv hjl).2
  -- the caster's honest view majority, with emissions
  have hsH : 4 * r.1.ΔAC * k + r.1.ΔAC ≤ r.2.horizon := by
    rw [hhs] at hlo
    push_cast at hlo
    linarith
  obtain ⟨hcard, hHk⟩ := nextSlot_view_majority hv hP.service
    (hrun.start.gst.trans (slotStart_le hσ)) hhs hq hh hy hjh
    (fun hseats hheld _ => nextSlot_participant_margin hrun (r.2.key h.signer) hσ hsH hseats hheld)
  -- the gate's FULL majority meets the honest majority
  let hon := fun x => r.2.point.HonestAt (r.2.key x)
    (min (4 * r.1.ΔAC * k + 6 * r.1.ΔAC) r.2.horizon)
  have hMaj := Finset.card_filter_add_card_filter_not (s := q.heads.participants) hon
  change _ < 2 * (q.heads.participants.filter hon).card at hcard
  obtain ⟨v, hvheld, -, hvH, hext⟩ := honestFull_of_olderFullWins hon (by
    have : (q.heads.participants.filter fun x => ¬ hon x).card <
      (q.heads.participants.filter hon).card := by omega
    convert this) (fun x hx hxH => by
    obtain ⟨a, -, -, -, hu⟩ := hHk x (Finset.mem_filter.mpr ⟨hx, hxH⟩)
    refine Finset.card_le_one.mpr fun b hb c hc' => ?_
    rw [Finset.mem_filter] at hb hc'
    exact (hu b hb.1 hb.2).trans (hu c hc'.1 hc'.2).symm) hG
  obtain ⟨a, -, hak, ⟨ia, hea, has⟩, hu⟩ := hHk v.signer
    (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hvheld, hvH⟩)
  obtain rfl : v = a := hu v hvheld rfl
  -- its payload was sampled by its cast and reaches the proposal's read
  obtain ⟨B₀, hB₀, rfl⟩ := (tally_frame_retained r.2 hv _ j hjl q hq).2 hC
  obtain ⟨qa, hqa, hqaa, hqah⟩ := emittedAt_iff.mp hea
  exact readyPayload_erase_iff.mpr (hP.sample_ready hk (relayed_of_valid hv).1
    (hP.reader hk).gst_le (by linarith) (by linarith) (payloadSample_of_emittedFull_honestCut hv hnc
      (relayed_of_valid hv).2 hea (honestAt_of_le (head_cast_sends hv hqa hqaa).2.1.le hqah)
      (store_subset_honestBlocks hv hjl hyj hB₀) (runExtends_of_tally hv hjl hyj hq hext)
      (has ▸ (emittedAt_time hv hea).2)))

end Consensus.EpbsGoldilocks

end
