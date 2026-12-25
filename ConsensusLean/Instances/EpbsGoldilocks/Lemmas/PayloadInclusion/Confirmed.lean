module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Line
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Majority
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.PayloadInclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.NextVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The payload of an honest, self-building proposer is confirmed

In a run that is sleepy from a start, let a proposer of a later slot be ready at its slot start,
honest one delay later, and carry its own bid. If its payload committee has a majority of members
that are ready two delays into the slot and stay honest for three more (`PayloadCommittee`), then
every ready read from ten delays after the slot start on is at or above FULL of its block
(`payload_confirmed_from`). The confirmed ledger of such a read lists the transactions of the
payload (`payload_lists_confirmed`). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start}

/-- A majority of ready members gives a majority of YES votes. -/
theorem PayloadVoted.majority {B : Beacon (Fintype.card V)} (h : PayloadVoted r B)
    (hc : PayloadCommittee r B.slot)
    (hd : 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ r.2.horizon) : PayloadMajority r B := by
  classical
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 ≤ 4 * r.1.ΔAC * (B.slot : Time) := mul_nonneg (by linarith) (Int.natCast_nonneg _)
  have clamp {W : Time} (hW : W ≤ 6 * r.1.ΔAC) : r.2.point.lookAhead W (4 * r.1.ΔAC * B.slot) =
      4 * r.1.ΔAC * B.slot + W := min_eq_left ((by linarith : _ ≤ _).trans hd)
  unfold PayloadCommittee at hc
  simp only [clamp (by linarith : 2 * r.1.ΔAC ≤ 6 * r.1.ΔAC),
    clamp (by linarith : 5 * r.1.ΔAC ≤ 6 * r.1.ΔAC)] at hc
  refine payloadMajority_iff.2 (lt_of_le_of_lt (Finset.card_le_card fun k hk =>
    (mem_payloadVoters.1 hk).1) (hc.trans_le ?_))
  refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_)
  obtain ⟨hk, hy, hh⟩ := Finset.mem_filter.mp hk
  obtain ⟨i, hs, ht⟩ := h.sent k hk ⟨by linarith, by linarith, hy⟩
  exact mem_payloadYes.2 ⟨hk, hh, i, ht, hs⟩

/-- **Every honest HEAD after the slot of `B` is at or above FULL**, for the block of a proposer
after the start, if the honest YES votes are a majority of the payload votes. -/
theorem payload_line_of_majority (hr : SleepyReadInputs ep V) (sleepy : SleepyFrom r st)
    (svc : ACService r st.gst r.2.horizon) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) (hs : st.slot < B.slot)
    (hready : ReadyRead ep r (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot + r.1.ΔAC))
    (henv : EnvelopeBy r B (4 * r.1.ΔAC * B.slot + r.1.ΔAC)) (hm : PayloadMajority r B)
    (hd : 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ r.2.horizon) :
    VotedLine r ⟨B.slot, B.root, st.gst, st.height⟩ (B.slot + 1) ⟨B.root, .full⟩ := by
  have hv := sleepy.clean.1
  have hte := proposed_time hB
  have hHP : HonestProposal r i B := ⟨hB, hhold⟩
  have hcast := hr.deadlineCast r st sleepy svc hB hs (by rw [hte]; exact hready)
    (by rw [hte]; exact hhold)
  have hvotes : ∀ a j, EmittedAt r a j → a.slot = B.slot → a.target = ⟨B.root, .pending⟩ :=
    fun a j ha has => heads_target_heldProposal hv hHP hcast ha has
  have hBH := honestProposal_mem_honestBlocks hv sleepy.clean.2 hHP (by omega)
  have start := sleepy.restart svc hHP hs hvotes hd
  have full : PayloadStart r ⟨B.slot, B.root, st.gst, st.height⟩ B :=
    ⟨start, svc, hBH, rfl, rfl, hvotes, henv, hm⟩
  exact ⟨start, svc, Nat.le_succ _, fun a j ha has => full.next_votes_full j a ha has⟩

/-- `payload_line_of_majority` for an honest, self-building proposer with a good committee, and the
envelope that it sends. -/
theorem payload_line_from (hr : SleepyReadInputs ep V) (sleepy : SleepyFrom r st)
    (svc : ACService r st.gst r.2.horizon) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) (hs : st.slot < B.slot)
    (hready : ReadyRead ep r (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot + r.1.ΔAC))
    (hown : B.acPayload.bid.builder = B.proposer) (hc : PayloadCommittee r B.slot)
    (hd : 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ r.2.horizon) :
    EnvelopeBy r B (4 * r.1.ΔAC * B.slot + r.1.ΔAC) ∧
      VotedLine r ⟨B.slot, B.root, st.gst, st.height⟩ (B.slot + 1) ⟨B.root, .full⟩ := by
  have hΔ := r.1.ΔAC_pos
  have hvoted := payloadVoted_from hr sleepy svc hB hs hready hhold hown
  obtain ⟨j, P, hPB, hsent, hj⟩ := hvoted.released
  have henv : EnvelopeBy r B (4 * r.1.ΔAC * B.slot + r.1.ΔAC) := envelopeBy_iff.2
    ⟨_, j, P, hsent, fun hf => hhold (r.2.faultyAt_mono (by linarith) hf), by linarith, hPB⟩
  exact ⟨henv, payload_line_of_majority hr sleepy svc hB hs hready hhold henv
    (hvoted.majority hc hd) hd⟩

/-- **The payload of an honest, self-building proposer is confirmed ten delays after the start of
its slot**, if more than half of its payload committee is ready and stays honest. -/
theorem payload_confirmed_from (hr : SleepyReadInputs ep V) (sleepy : SleepyFrom r st)
    (svc : ACService r st.gst r.2.horizon) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) (hs : st.slot < B.slot)
    (hready : ReadyRead ep r (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot + r.1.ΔAC))
    (hown : B.acPayload.bid.builder = B.proposer) (hc : PayloadCommittee r B.slot)
    {y : V} {u : Time} (hu : 4 * r.1.ΔAC * B.slot + 10 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    RunExtends r ⟨B.root, .full⟩ (confirmedRead r y u) := by
  have hΔ := r.1.ΔAC_pos
  have hBH := honestProposal_mem_honestBlocks sleepy.clean.1 sleepy.clean.2 ⟨hB, hhold⟩ (by omega)
  obtain ⟨henv, line⟩ := payload_line_from hr sleepy svc hB hs hready hhold hown hc
    (le_trans (by linarith) hy.2.1)
  refine line.confirms_full hBH (Nat.lt_succ_self _)
    ⟨B, hBH, .single ⟨B, hBH, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩⟩ ?_ ?_ hy
  · obtain ⟨v, j, P, h1, h2, h3, h4⟩ := envelopeBy_iff.1 henv
    exact envelopeBy_iff.2 ⟨v, j, P, h1, h2, h3.trans (by push_cast; linarith), h4⟩
  · unfold updateTime; push_cast; linarith

/-- **The transactions of a confirmed payload are in the confirmed ledger, in a payload**: if
`y` is ready at `u` and its confirmed read then is at or above FULL of a proposal `B`, the confirmed
ledger of `y` at `u` lists every transaction of the payload that an envelope for `B` carries. -/
theorem payload_lists_confirmed (hclean : CleanRun r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) {y : V} {u : Time} (hy : ReadyRead ep r y u)
    (h : RunExtends r ⟨B.root, .full⟩ (confirmedRead r y u)) {P : Envelope (Fintype.card V)}
    (hP : P.Binds B id) {x : Tx} (hx : x ∈ Blocks.decodeTxs P.payload) :
    PayloadLists r .confirmed y u x := by
  obtain ⟨s, hs, hon⟩ := onChain_of_runExtends_status hclean hB hy h
  obtain rfl : Status.full = s := hs.resolve_left (by simp)
  have hd : P.payload = B.acPayload.bid.digest := hP.2.2.2
  refine ⟨?_, B, (proposed_slot_pos hB).ne', hon, hd ▸ hx⟩
  change x ∈ Family.out (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)) .confirmed
  rw [out_confirmed_eq, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨(B, .full), hon, mem_canonicalTxs_full (proposed_slot_pos hB).ne' (hd ▸ hx)⟩

end Consensus.EpbsGoldilocks

end
