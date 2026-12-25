module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.PayloadInclusion
import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgAdmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Canonical.Unforgeable
import ConsensusLean.Lemmas.Model.NodeInduction
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Bids
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Experiment: under the rule "always", good slots are today's leader pattern

Every proposal carries its proposer's own bid (`proposed_own_bid`). So good slots recur where ready
proposers recur and the payload committees are good (`payloadSlotsOn_of_led`). -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Family Wire

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

private theorem propose_own {p : Model.Public} {L : Local ep p} {s : Nat} {it : Item p.n} {cs}
    (h : (.item it, cs) ∈ (Family.act L (.propose s)).2) :
    it.header.bid.builder = L.node.ac.proposerKey := by
  classical
  simp only [Family.act] at h
  split at h
  · cases h
  · rename_i d hd he
    cases List.mem_singleton.1 h
    change hd.bid.builder = _
    change (AC.proposal (params L) (eraseState L.node.ac)
      (eraseFrame (Node.frame L.node)) L.time).2 = some (d, hd) at he
    simp only [AC.proposal] at he
    split at he
    · cases he
    · cases he; rfl

/-- **Every proposal carries its proposer's own bid.** -/
theorem proposed_own_bid {r : (epbsSystem ep V).Run} {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) : B.acPayload.bid.builder = B.proposer := by
  obtain ⟨htick, o, ho, it, hm, ha, hBi⟩ := hB
  have hbid : it.header.bid = B.acPayload.bid := by
    have h (C : Beacon (Fintype.card V)) (hC : B = C) : B.acPayload.bid = C.acPayload.bid :=
      hC ▸ rfl
    exact (h _ hBi).symm
  let rho := r.2
  let u := r.2.key B.proposer
  obtain ⟨hpos, -, he⟩ := released_proposer_item_tick_at (r := r) (.inl htick) ho hm ha
  obtain ⟨-, ⟨args, hmem, -⟩, -, -, reach⟩ := released_item_propose_read (r := r) hpos he ho hm
  have hQ := reach (fun U => OffersOk U ∧ U.key = rho.ownKey u)
    (fun U d h => ⟨h.1.act d, (congrArg Prod.fst (act_key_time U d)).trans h.2⟩)
    (fun U o ds h => ⟨h.1.recordOwn o ds,
      (congrArg Prod.fst (recordOwn_key_time U o ds)).trans h.2⟩)
    (fun U _ _ h => ⟨(offersOk_iff _).2 ((offersOk_iff U).1 h.1), h.2⟩)
    ⟨offersOk_atCut r u i,
      FGProjection.RunCuts.key_stateBefore rho (Fintype.card_pos_iff.mpr ⟨u⟩) i u⟩
  rw [← hbid, propose_own hmem, ((offersOk_iff _).1 hQ.1).1, hQ.2]
  exact r.2.key.symm_apply_apply _

/-- **Good slots recur where today's leader pattern does**, if the payload committees are good. -/
theorem payloadSlotsOn_of_led {rho : Model.Run (epbsFamily ep) E} {X : ℕ+} {a b : Time}
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X a b)
    (hc : ∀ s : Nat, 4 * E.ΔAC * s ≤ b → PayloadCommittee (ep := ep) ⟨E, rho⟩ s) :
    PayloadSlotsOn rho X a b := by
  intro t ht hb hh
  have he : t + (((X : Nat) + 0 : Nat) : Time) * (4 * E.ΔAC) = t + delays rho (4 * X) := by
    change _ = t + ((4 * (X : Nat) : Nat) : Time) * E.ΔAC
    push_cast; ring
  obtain ⟨s, h1, h2, h3⟩ := hled t ht (he.trans_le hb) (he.trans_le hh)
  have hs : (s : Time) * (4 * E.ΔAC) = 4 * E.ΔAC * s := mul_comm _ _
  have h2' : 4 * E.ΔAC * s ≤ t + delays rho (4 * X) := by
    refine (hs.ge.trans h2).trans_eq ?_
    change t + ((X : Nat) : Time) * (4 * E.ΔAC) = t + ((4 * (X : Nat) : Nat) : Time) * E.ΔAC
    push_cast; ring
  refine ⟨s, h1.trans_eq hs, h2', ?_, fun _ _ hB _ => proposed_own_bid hB, hc s (h2'.trans hb)⟩
  have h := h3 0 List.mem_cons_self
  change Blocks.HonestReadyIn _ _ _ _ _ ((s : Time) * (4 * E.ΔAC)) _ at h
  rw [hs] at h
  exact h

end Consensus.EpbsGoldilocks

end
