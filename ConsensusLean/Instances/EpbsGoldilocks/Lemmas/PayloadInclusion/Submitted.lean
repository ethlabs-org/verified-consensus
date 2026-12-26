module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.PayloadInclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Bids
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Release
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # An honest, self-building proposer is a good builder

An honest proposer that is ready at its slot start, honest one delay later, and builds its own
payload has every available transaction in it (`own_goodBuilder`), and its payload is out in time
(`own_payloadOut`). Its payload is its mempool. -/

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

/-- **An honest proposer that builds its own payload is a good builder**, from three delays after
the network is synchronous on. -/
theorem own_goodBuilder {g : Time} (hsync : ((epbsSystem ep V).log r).PSync r.2.point g) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hg : g + 3 * r.1.ΔAC < 4 * r.1.ΔAC * B.slot)
    (hready : ReadyRead ep r (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot))
    (hown : B.acPayload.bid.builder = B.proposer) : GoodBuilder r.2 B := by
  rintro x ⟨s, ⟨w, τ, h0, hτ, hsub⟩, hs⟩
  have hΔ := r.1.ΔAC_pos
  refine Or.inr ?_
  rw [own_digest hB hown, Blocks.decode_encodeTxs]
  exact tx_mem_mempool_of_ready hsync ⟨w, τ, h0, hτ.trans (le_max_left s g), hsub⟩
    (le_max_right s g) (by rcases max_choice s g with h | h <;> rw [h] <;> linarith) hready

/-- **The payload of an honest proposer that builds it itself is out in time.** -/
theorem own_payloadOut (hclean : CleanRun r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hown : B.acPayload.bid.builder = B.proposer) :
    PayloadOut r.2 B := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨P, hP, hheld⟩ :=
    ownEnvelope_held hclean.1 hclean.2 hB (proposed_slot_pos hB.1) hown
  have ht : r.2.cutTime (i + 1) = 4 * r.1.ΔAC * B.slot := proposed_time hB.1
  refine ⟨_, i + 1, P, ⟨(List.getElem?_eq_some_iff.mp hB.1.1).1, fun hf => hB.2
    (r.2.point.faultyAt_mono ?_ hf)⟩, ?_, hheld, hP⟩
  · rw [ht]; exact le_add_of_nonneg_right hΔ.le
  · rw [ht]; exact le_add_of_nonneg_right hΔ.le

end Consensus.EpbsGoldilocks

end
