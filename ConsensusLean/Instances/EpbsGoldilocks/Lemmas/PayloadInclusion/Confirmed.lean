module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Line
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Majority
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Ballots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Chain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.NextVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Read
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

/-! # The payload of a good slot is confirmed

`GoodBlock r i B`: `B` is the block of a good slot (`GoodSlot`), proposed at event `i`. In a run
that is sleepy from an earlier start, an honest node has its payload one delay into the slot, every
ready member of the payload committee votes YES, and those votes are a majority. So every honest
HEAD of a later slot is at or above FULL of `B` (`GoodBlock.line`), and so is every ready read from
ten delays after the slot start on (`GoodBlock.confirmed`), which lists every available transaction
(`GoodBlock.lists`). The builder may be anybody. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start}

/-- **The block of a good slot**, proposed at event `i`. -/
structure GoodBlock (r : (epbsSystem ep V).Run) (i : Nat) (B : Beacon (Fintype.card V)) :
    Prop where
  proposed : Proposed ep r i B
  ready : ReadyRead ep r (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot)
  hold : r.2.point.HonestAt (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
  builder : GoodBuilder r.2 B
  out : EnvelopeBy r B (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
  committee : PayloadCommittee r.2 B.slot

/-- A payload that is out in time came to an honest node by one delay into the slot. -/
theorem envelopeBy_of_out (hv : (epbsSystem ep V).Valid r) {B : Beacon (Fintype.card V)}
    (h : PayloadOut r.2 B) (hd : 4 * r.1.ΔAC * B.slot + r.1.ΔAC ≤ r.2.horizon) :
    EnvelopeBy r B (4 * r.1.ΔAC * B.slot + r.1.ΔAC) := by
  obtain ⟨v, i, P, ⟨hi, hh⟩, ht, hP, hb⟩ := h hd
  obtain ⟨j, hj, hs⟩ := Family.envelope_admitted hv v hP
  have hle : evtTime r j ≤ r.2.cutTime i := by
    cases i with
    | zero => omega
    | succ n => exact evtTime_mono hv (Nat.le_of_lt_succ hj) hi
  exact envelopeBy_iff.2 ⟨v, j, P, hs, fun hf => hh (r.2.point.faultyAt_mono hle hf),
    hle.trans ht, hb⟩

/-- **A good committee gives a majority of YES votes**, if its ready members vote YES. A seat that
is honest when the votes are read has a vote only if its node was awake to cast it. -/
theorem payloadMajority_of_committee (hv : (epbsSystem ep V).Valid r)
    {B : Beacon (Fintype.card V)} (hc : PayloadCommittee r.2 B.slot)
    (hd : 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ r.2.horizon)
    (yes : ∀ k ∈ r.2.sel (.ptc B.slot),
      ReadyRead ep r (r.2.key k) (4 * r.1.ΔAC * B.slot + 2 * r.1.ΔAC) →
      ∃ i, SendOrAdmitAt r (r.2.key k) i (.ptc (yesBallot B k)) ∧
        evtTime r i = 4 * r.1.ΔAC * B.slot + 2 * r.1.ΔAC) : PayloadMajority r B := by
  classical
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 ≤ 4 * r.1.ΔAC * (B.slot : Time) := mul_nonneg (by linarith) (Int.natCast_nonneg _)
  have clamp {W : Time} (hW : W ≤ 6 * r.1.ΔAC) : r.2.point.lookAhead W (4 * r.1.ΔAC * B.slot) =
      4 * r.1.ΔAC * B.slot + W := min_eq_left ((by linarith : _ ≤ _).trans hd)
  unfold PayloadCommittee at hc
  simp only [clamp (by linarith : 2 * r.1.ΔAC ≤ 6 * r.1.ΔAC),
    clamp (by linarith : 5 * r.1.ΔAC ≤ 6 * r.1.ΔAC)] at hc
  refine payloadMajority_iff.2 ((Finset.card_le_card fun k hk => ?_).trans_lt (hc.trans_le
    (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_))))
  · obtain ⟨hsel, h⟩ := mem_payloadVoters.1 hk
    refine Finset.mem_filter.2 ⟨hsel, fun hh => ?_⟩
    obtain ⟨j, a, ht, hs, rfl, has⟩ := h.resolve_left (not_not.2 hh)
    obtain ⟨n, -, hvote⟩ := votesAt_of_call hv (msgCallAt_of_sendOrAdmit hv hs)
      fun hf => hh (r.2.point.faultyAt_mono (by rw [ht]; linarith) hf)
    have := hvote.awake hv
    rwa [hvote.time.1, has] at this
  · obtain ⟨hk, hy, hh⟩ := Finset.mem_filter.mp hk
    obtain ⟨i, hs, ht⟩ := yes k hk ⟨by linarith, by linarith, hy⟩
    exact mem_payloadYes.2 ⟨hk, hh, i, ht, hs⟩

namespace GoodBlock

variable {i : Nat} {B : Beacon (Fintype.card V)}

theorem pos (h : GoodBlock r i B) : 0 < B.slot := proposed_slot_pos h.proposed

theorem honest (h : GoodBlock r i B) (hclean : CleanRun r) : B ∈ HonestBlocks r :=
  honestProposal_mem_honestBlocks hclean.1 hclean.2 ⟨h.proposed, h.hold⟩ h.pos

theorem binds (h : GoodBlock r i B) : ∃ P : Envelope (Fintype.card V), P.Binds B id :=
  let ⟨_, _, P, _, _, _, hP⟩ := envelopeBy_iff.1 h.out
  ⟨P, hP⟩

/-- **Every honest HEAD after a good slot is at or above FULL of its block.** -/
theorem line (h : GoodBlock r i B) (hr : SleepyReadInputs ep V) (sleepy : SleepyFrom r st)
    (svc : ACService r st.gst r.2.horizon) (hs : st.slot < B.slot)
    (hd : 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ r.2.horizon) :
    VotedLine r ⟨B.slot, B.root, st.gst, st.height⟩ (B.slot + 1) ⟨B.root, .full⟩ := by
  have hv := sleepy.clean.1
  have henv := h.out
  have hte := proposed_time h.proposed
  have hHP : HonestProposal r i B := ⟨h.proposed, h.hold⟩
  have hcast := hr.deadlineCast r st sleepy svc h.proposed hs (by rw [hte]; exact h.ready)
    (by rw [hte]; exact h.hold)
  have hvotes : ∀ a j, EmittedAt r a j → a.slot = B.slot → a.target = ⟨B.root, .pending⟩ :=
    fun a j ha has => heads_target_heldProposal hv hHP hcast ha has
  obtain ⟨v, j, P, hsent, hh, hj, hP⟩ := envelopeBy_iff.1 henv
  have start := sleepy.restart svc hHP hs hvotes hd
  have full : PayloadStart r ⟨B.slot, B.root, st.gst, st.height⟩ B :=
    ⟨start, svc, h.honest sleepy.clean, rfl, rfl, hvotes, henv,
      payloadMajority_of_committee hv h.committee hd fun k hk hy =>
        ready_member_votes_yes sleepy svc hHP hs hvotes hP hh hsent hj hk hy⟩
  exact ⟨start, svc, Nat.le_succ _, fun a j ha has => full.next_votes_full j a ha has⟩

/-- **The payload of a good slot is confirmed ten delays after the slot start.** -/
theorem confirmed (h : GoodBlock r i B) (hr : SleepyReadInputs ep V) (sleepy : SleepyFrom r st)
    (svc : ACService r st.gst r.2.horizon) (hs : st.slot < B.slot) {y : V} {u : Time}
    (hu : 4 * r.1.ΔAC * B.slot + 10 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    RunExtends r ⟨B.root, .full⟩ (confirmedRead r y u) := by
  have hΔ := r.1.ΔAC_pos
  have hBH := h.honest sleepy.clean
  refine (h.line hr sleepy svc hs (le_trans (by linarith) hy.2.1)).confirms_full hBH
    (Nat.lt_succ_self _) ⟨B, hBH, .single ⟨B, hBH, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩⟩ ?_ ?_ hy
  · obtain ⟨v, j, P, h1, h2, h3, h4⟩ := envelopeBy_iff.1 h.out
    exact envelopeBy_iff.2 ⟨v, j, P, h1, h2, h3.trans (by push_cast; linarith), h4⟩
  · unfold updateTime; push_cast; linarith

/-- **From ten delays after a good slot start on, every ready confirmed ledger lists every
transaction that was available for the slot.** -/
theorem lists (h : GoodBlock r i B) (hr : SleepyReadInputs ep V) (sleepy : SleepyFrom r st)
    (svc : ACService r st.gst r.2.horizon) (hs : st.slot < B.slot) {x : Tx}
    (hx : Available r.2 x B.slot) {y : V} {u : Time}
    (hu : 4 * r.1.ΔAC * B.slot + 10 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    x ∈ ((epbsSystem ep V).trace r).readAt .confirmed y u := by
  have hclean := sleepy.clean
  obtain ⟨A, hA, h0, -, hxA, hz⟩ := h.builder.full hclean (h.honest hclean) h.pos.ne' h.binds hx
    (h.confirmed hr sleepy svc hs hu hy)
  exact mem_confirmed_of_payload hclean hA h0 hy hz hxA

end GoodBlock

end Consensus.EpbsGoldilocks

end
