module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Sleepy inclusion with the proposer honest through its hold

This is `SleepyLayer1.ProposalCoverage`: a proposer ready at its slot start and honest one delay
later has its proposal in every confirmed read six delays on. Every honest HEAD of the proposal's
slot targets the proposal (`heads_target_heldProposal`, from the deadline replay). So a run that is
sleepy from an earlier start is also sleepy from the proposal (`SleepyFrom.restart`): what an honest
validator can still act on from before is below a HEAD of the slot, hence at or below the proposal.
And every ready read from the update of a start's slot on covers the block of the start
(`start_le_confirmedRead`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start}

/-- **Every honest HEAD of a held proposal's slot targets the proposal's PENDING node.** Early casts
take the walk tip, of the current slot; deadline casts replay the proposer's walk. -/
theorem heads_target_heldProposal (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hcast : DeadlineCastInputsSubset r i B) {a : HeadVote (Fintype.card V)} {j : Nat}
    (hE : EmittedAt r a j) (ha : a.slot = B.slot) : a.target = ⟨B.root, .pending⟩ :=
  emitted_target_of_deadline_at hv hB (proposed_slot_pos hB.1) hE ha
    fun _ _ hq hh hs hy ht => (deadline_cast_target_of_subset hv hB hcast hq hh hs ht hy).1

/-- **A sleepy run can start again at a later honest proposal** that every honest HEAD of its slot
targets. -/
theorem SleepyFrom.restart (sleepy : SleepyFrom r st) (svc : ACService r st.gst r.2.horizon)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : st.slot < B.slot)
    (hvotes : ∀ a j, EmittedAt r a j → a.slot = B.slot → a.target = ⟨B.root, .pending⟩)
    (hd : updateTime r B.slot ≤ r.2.horizon) :
    SleepyFrom r ⟨B.slot, B.root, st.gst, st.height⟩ := by
  have hv := sleepy.clean.1
  have hΔ := r.1.ΔAC_pos
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨a₀, j₀, ha₀, has₀, -⟩ := honest_vote_exists sleepy (r.2.key B.proposer) hs.le hd
  have hsB : 4 * r.1.ΔAC * st.slot ≤ 4 * r.1.ΔAC * B.slot := slotStart_le hs.le
  have hstB : RunExtends r st.node ⟨B.root, .pending⟩ :=
    hvotes a₀ j₀ ha₀ has₀ ▸ sleepy.start_le_vote svc ha₀ (hs.le.trans has₀.ge)
  -- a confirmation of an earlier slot is below a HEAD of the proposal's slot
  have below {y : V} {k p s : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r k))
      (hσ : st.slot ≤ s) (hx : SlottedConfirmation r y k p s x) (h : s < B.slot) :
      RunExtends r x ⟨B.root, .pending⟩ :=
    hvotes a₀ j₀ ha₀ has₀ ▸ sleepy.confirmed_le_vote svc hy hσ hx ha₀ (has₀ ▸ h)
  refine ⟨sleepy.clean, sleepy.fail, ⟨sleepy.start.gst.trans hsB, ?_, ?_, ?_, ?_, ?_⟩,
    fun t h0 => sleepy.population t (hsB.trans h0), fun t h0 => sleepy.committee t (hsB.trans h0)⟩
  · intro a j ha has
    have hBh := honestProposal_mem_honestBlocks (r := r) hv sleepy.clean.2 hB
      (proposed_slot_pos hB.1)
    exact hvotes a j ha has ▸ ⟨B, hBh, .refl⟩
  · intro y j hj l hl hlt hlive
    rcases Nat.lt_or_ge l.slot st.slot with h | h
    · exact (sleepy.start.locks y j hj l hl h (hs.trans hlive)).trans hstB
    · obtain ⟨k, hk, p, w, hw, hlw⟩ := lockOrigin_slotted_atCut hv j hj l hl
      exact hlw.trans (below (honestCut_of_le hv (Nat.succ_le_of_lt hk) hj).2 h hw hlt)
  · intro y j a hsign hy hh hlt
    obtain ⟨t, o, hsend, ho, hm⟩ := signAt_released hsign
    obtain ⟨c, hc, hac⟩ := attestation_source_from sleepy.clean sleepy.start hsend ho hm hh hy
    refine hac.trans ?_
    rcases eventFrom_iff.mp hc with rfl | ⟨w, k, p, s, hk, hw, hσ, hc⟩
    · exact hstB
    have hj : j < r.2.events.length := by
      obtain h | ⟨o', h⟩ := hsend <;> exact (List.getElem?_eq_some_iff.mp h).1
    have hkj := evtTime_mono hv (Nat.le_of_lt_succ hk) hj
    have hsB' : s ≤ B.slot := by
      by_contra! h
      have h1 := slotStart_le (E := r.1) (Nat.succ_le_of_lt h)
      have h2 := event_label_le hv hc
      change _ < 4 * r.1.ΔAC * (B.slot + 1 : Nat) at hlt
      linarith
    rcases hsB'.lt_or_eq with h | rfl
    · exact below hw hσ hc h
    · obtain ⟨-, n, -, v, -, hv', -, hvs, hcv⟩ := hc.sleepy_supporter sleepy svc hσ hw
        (laws.cutTime_le_horizon (k + 1) (hc.event_lt_length))
      rwa [hvotes v n hv' hvs] at hcv
  · exact fun hn S hS hj => (sleepy.start.low hn S hS hj).trans hstB
  · exact fun y j hj X hX hXr => sleepy.start.height_lt sleepy.clean hj
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1 (fun _ h => h) hX
      (x := ⟨B.root, .pending⟩) hXr hstB

/-- **Sleepy inclusion under hold**, for a proposal after the start. -/
theorem heldProposalCoverage (hr : SleepyReadInputs ep V) (sleepy : SleepyFrom r st)
    (svc : ACService r st.gst r.2.horizon)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hs : st.slot < B.slot)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {u : Time} (hu : evtTime r i + 6 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y u) := by
  have hcast := hr.deadlineCast r st sleepy svc hB hs hready hhold
  rw [proposed_time hB] at hhold hu
  have hHP : HonestProposal r i B := ⟨hB, hhold⟩
  exact start_le_confirmedRead (sleepy.restart svc hHP hs
    (fun a j ha has => heads_target_heldProposal sleepy.clean.1 hHP hcast ha has)
    (le_trans hu hy.2.1)) svc hu hy

end Consensus.EpbsGoldilocks

end
