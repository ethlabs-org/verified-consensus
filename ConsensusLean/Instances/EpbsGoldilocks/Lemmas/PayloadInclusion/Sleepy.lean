module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Defs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Release
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # In a sleepy run the payload of an honest, self-building proposer is voted for

A proposer that is ready at the start of its slot and honest one delay later, and whose block
carries its own bid, sends the envelope by the start of the slot (`ownEnvelope_sent`). Every honest
HEAD of the slot is for the block, so each ready member of the payload committee votes YES
(`ready_member_votes_yes`). This holds from any start (`payloadVoted_from`), so from genesis
(`payloadVoted_of_sleepy`). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start}

/-- **The payload is out and voted for**, when every honest HEAD of the slot is for the block, in a
run that is sleepy from an earlier start. -/
theorem payloadVoted_of_heads (sleepy : SleepyFrom r st) (svc : ACService r st.gst r.2.horizon)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : st.slot < B.slot)
    (hown : B.acPayload.bid.builder = B.proposer)
    (hvotes : ∀ a j, EmittedAt r a j → a.slot = B.slot → a.target = ⟨B.root, .pending⟩) :
    PayloadVoted r B := by
  have hv := sleepy.clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨j, P, hPb, hsend, hj⟩ := ownEnvelope_sent hv sleepy.clean.2 hB (by omega) hown
  refine ⟨⟨j, P, hPb, hsend, hj⟩, fun k hk hy => ?_⟩
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r j) := fun hf =>
    hB.2 (r.2.point.faultyAt_mono (hj.trans (le_add_of_nonneg_right hΔ.le)) hf)
  exact ready_member_votes_yes sleepy svc hB hs hvotes hPb hx hsend
    (hj.trans (le_add_of_nonneg_right hΔ.le)) hk hy

/-- `payloadVoted_of_heads` for a proposer ready at its slot start and honest one delay later. -/
theorem payloadVoted_from (hr : SleepyReadInputs ep V) (sleepy : SleepyFrom r st)
    (svc : ACService r st.gst r.2.horizon) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) (hs : st.slot < B.slot)
    (hready : ReadyRead ep r (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot + r.1.ΔAC))
    (hown : B.acPayload.bid.builder = B.proposer) : PayloadVoted r B := by
  have hte := proposed_time hB
  have hHP : HonestProposal r i B := ⟨hB, hhold⟩
  have hcast := hr.deadlineCast r st sleepy svc hB hs (by rw [hte]; exact hready)
    (by rw [hte]; exact hhold)
  exact payloadVoted_of_heads sleepy svc hHP hs hown fun a j ha has =>
    heads_target_heldProposal sleepy.clean.1 hHP hcast ha has

/-- **In a sleepy run, the payload of an honest, self-building proposer comes out with the block,
and every ready member of the payload committee votes YES for it.** -/
theorem payloadVoted_of_sleepy (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V)
    (hrun : RunSleepy r) {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot + r.1.ΔAC))
    (hown : B.acPayload.bid.builder = B.proposer) : PayloadVoted r B :=
  payloadVoted_from hr hrun.fromGenesis (h.service r hrun.clean.1 hrun.clean.2 hrun.sleepy) hB
    (proposed_slot_pos hB) hready hhold hown

end Consensus.EpbsGoldilocks

end
