module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.PayloadInclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Bids
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Confirmed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Release
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A submitted transaction reaches the ledger through the payload

An honest, self-building proposer that is ready at its slot start has every transaction that was
submitted to an honest, awake validator more than one delay before, and its payload is its mempool.
So a ready reader whose confirmed read is at or above FULL of the block lists the transaction
(`submitted_lists_of_full`). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A self-built payload is the proposer's mempool** at the slot start (`released_self_bid`). -/
theorem own_digest {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hown : B.acPayload.bid.builder = B.proposer) : B.acPayload.bid.digest =
      Blocks.encodeTxs (Model.mempool r.2.inbox (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot)) := by
  obtain ⟨htick, o, ho, it, hm, ha, hBi⟩ := hB
  have h (C : Beacon (Fintype.card V)) (hC : B = C) : B.acPayload.bid = C.acPayload.bid := hC ▸ rfl
  have hbid : it.header.bid = B.acPayload.bid := (h _ hBi).symm
  rw [← hbid]
  refine released_self_bid r.2 (.inl htick) ho hm ha ?_
  rw [hbid, hown]
  exact (r.2.key.symm_apply_apply _).symm

/-- **What was submitted before the block is in its payload**: `x`, submitted by `s` to an honest,
awake validator, more than one delay before the slot start of `B`. -/
theorem submitted_mem_payload (hclean : CleanRun r) {g s : Time} {x : Tx}
    (hsync : ((epbsSystem ep V).log r).PSync r.2.point g) (hx : r.2.point.SubmittedToSome x s)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hg : g + r.1.ΔAC < 4 * r.1.ΔAC * B.slot) (hs : s + r.1.ΔAC < 4 * r.1.ΔAC * B.slot)
    (hready : ReadyRead ep r (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot))
    (hown : B.acPayload.bid.builder = B.proposer) :
    ∃ P : Envelope (Fintype.card V), P.Binds B id ∧ x ∈ Blocks.decodeTxs P.payload := by
  obtain ⟨-, P, hP, -⟩ :=
    ownEnvelope_sent hclean.1 hclean.2 hB (proposed_slot_pos hB.1) hown
  refine ⟨P, hP, ?_⟩
  obtain ⟨w, τ, h0, hτ, hsub⟩ := hx
  rw [show P.payload = _ from hP.2.2.2.trans (own_digest hB.1 hown), Blocks.decode_encodeTxs]
  exact tx_mem_mempool_of_ready hsync ⟨w, τ, h0, hτ.trans (le_max_left s g), hsub⟩
    (le_max_right s g) (by rcases max_choice s g with h | h <;> rw [h] <;> assumption) hready

/-- **A reader of the payload lists what was submitted before the block.** -/
theorem submitted_lists_of_full (hclean : CleanRun r) {g s : Time} {x : Tx}
    (hsync : ((epbsSystem ep V).log r).PSync r.2.point g) (hx : r.2.point.SubmittedToSome x s)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hg : g + r.1.ΔAC < 4 * r.1.ΔAC * B.slot) (hs : s + r.1.ΔAC < 4 * r.1.ΔAC * B.slot)
    (hready : ReadyRead ep r (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot))
    (hown : B.acPayload.bid.builder = B.proposer) {y : V} {u : Time} (hy : ReadyRead ep r y u)
    (h : RunExtends r ⟨B.root, .full⟩ (confirmedRead r y u)) :
    PayloadLists r .confirmed y u x :=
  let ⟨_, hP, hxP⟩ := submitted_mem_payload hclean hsync hx hB hg hs hready hown
  payload_lists_confirmed hclean hB.1 hy h hP hxP

end Consensus.EpbsGoldilocks

end
