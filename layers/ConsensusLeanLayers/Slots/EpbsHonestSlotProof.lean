module
public import ConsensusLeanLayers.Slots.EpbsHonestSlot
import ConsensusLeanLayers.Slots.EpbsCatchUp
import ConsensusLeanLayers.Slots.EpbsContinues
import ConsensusLeanLayers.Slots.EpbsCorrect
import ConsensusLeanLayers.Slots.EpbsFed
import ConsensusLeanLayers.Slots.EpbsFollows
import ConsensusLeanLayers.Slots.EpbsGenuine
import ConsensusLeanLayers.Slots.EpbsHealthyProof
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsIncludes
import ConsensusLeanLayers.Slots.EpbsMessages
import ConsensusLeanLayers.Slots.EpbsPersists
import ConsensusLeanLayers.Slots.EpbsReads
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsSent
import ConsensusLeanLayers.Slots.EpbsShows
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Submitted
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Both committees vote for an honest proposal: the proof

An honest, ready proposer is the sole leader of its slot (`led_proposal`). So once the run is in
order, all vote for its block, and every member of the payload committee finds this block
(`Takes.agreed` and `Takes.reported`). A payload that is out has arrived when they vote
(`payload_there`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **Both committees vote for the block** of an honest proposer, from a settled slot on. -/
private theorem committees_vote [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) {g : Time} {life a n : Nat} (H : Takes r (catchUp r) (lookAhead r) 0 life a)
    (settled : ∀ s ≥ a, time r (4 * s + 2) ≤ r.2.horizon → (outcome r (catchUp r) (lookAhead r) 0).Settled life a s) (han : a ≤ n) (P : Prompt r g r.2.horizon) (hg : g ≤ time r (4 * (n + 1)))
    (passed : time r (4 * n + 2) ≤ r.2.horizon → Passed (heardRun r (catchUp r) (lookAhead r) 0) (mail r) n) {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hBs : B.slot = n + 1)
    (hr : r.2.point.Ready (catchUp r) (r.2.key B.proposer) (time r (4 * (n + 1)))) (hh : r.2.point.HonestAt (r.2.key B.proposer) (time r (4 * (n + 1) + 1))) : CommitteesVote r B := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hW := look_ahead (r := r)
  have e1 : 4 * r.1.ΔAC * (B.slot : Time) + r.1.ΔAC = time r (4 * (n + 1) + 1) := by rw [hBs]; unfold time; push_cast; ring
  have e2 : 4 * r.1.ΔAC * (B.slot : Time) + 2 * r.1.ΔAC = time r (4 * (n + 1) + 2) := by rw [hBs]; unfold time; push_cast; ring
  have led := fun hz : time r (4 * (n + 1) + 2) ≤ r.2.horizon =>
    led_proposal hc (W := lookAhead r) (η := 0) hB hBs hr ((time_mono (by omega)).trans hz) hh (passed ((time_mono (by omega)).trans hz))
  refine ⟨?_, fun out k hk hkr => ?_, fun hown => EpbsGoldilocks.own_payloadOut ⟨hc.exec, hc.digests⟩ ⟨hB, e1 ▸ hh⟩ hown, fun out com z hz v hv' => ?_⟩
  · intro t hz k hk hkr hkh
    change r.2.point.Ready (catchUp r) _ _ at hkr
    simp only [t, e2] at hz hkr hkh
    obtain ⟨p, Q, hQ, eQ⟩ := led hz
    obtain ⟨votes, -⟩ := H.agreed n p Q ⟨B.root⟩ (settled n han ((time_mono (by omega)).trans hz)) (settled _ (by omega) hz) hQ eQ
    let w := epbsToday r (catchUp r) (lookAhead r) 0
    have hK : w.committee (n + 1) = (r.2.sel (.c1 (n + 1))).map r.2.key.toEmbedding := watched_eq (catchUp r) (lookAhead r) 0 (time_mono (by omega)) (time_lt (T := 4 * (n + 1) + 2) (by omega))
    have hvoter : r.2.key k ∈ w.voters (n + 1) := ready_voter hc 0 (by linarith [catchUp_ge (r := r)]) (by linarith) hz (Finset.mem_inter.2 ⟨by
      have hr : (w.view (n + 1)).Ready w.catchUp (r.2.key k) (w.time (n + 1) 2) := ⟨hkh, hkr.2⟩
      simpa [EnvPoint.readyAt] using hr, hK ▸ Finset.mem_map.2 ⟨k, hBs ▸ hk, rfl⟩⟩)
    obtain ⟨j, y, h1, h2, h3, -⟩ := vote_is hc hW (c := catchUp r) (η := 0) hvoter
    have hkk : r.2.ownKey (r.2.key k) = k := r.2.key.symm_apply_apply k
    have hy : y.signer = k := (((event_casts hv (r.2.key k) j).own _ h1).1).trans hkk
    -- a vote with this place is for the block, with the payload still open
    have open_block : ∀ {x : EpbsGoldilocks.Node}, spot r x = ⟨⟨B.root⟩, .open⟩ → x = ⟨B.root, .pending⟩ := fun {x} h4 => by
      have h5 : x.root = B.root := congrArg (fun X : Spot r => X.block.root) h4
      have h8 : payload x.status = .open := congrArg (fun X : Spot r => X.payload) h4
      have h9 : x.status = .pending := by
        revert h8
        cases x.status <;> simp [payload]
      exact (EpbsGoldilocks.Node.mk.injEq ..).mpr ⟨h5, h9⟩
    have ht := open_block (h3.symm.trans (votes _ hvoter))
    refine ⟨⟨j, ?_⟩, fun b l hb hbs hE => ?_⟩
    · have he : y = ⟨k, B.slot, ⟨B.root, .pending⟩⟩ := by
        obtain ⟨_, _, _⟩ := y
        simp_all
      obtain ⟨e, he', a, ha, m, hm, hmy⟩ := id h1
      exact he ▸ ⟨trivial, (cast_event hv h1).1, e, he', a, ha, .inl ⟨m, hm, hmy⟩⟩
    · subst hb
      obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.1 hE
      have hcast : CastIn (sp := paramsOf r (r.2.key b.signer)) (eventLog r (r.2.key b.signer) l) (.head b) := (Family.mem_talliesAt hv hq hqa).1
      obtain rfl := (one_head hv hcast h1 (hbs.trans (hBs.trans h2.symm))).2
      exact ht
  · rw [e2] at hkr ⊢
    have hz := hkr.2.1
    have e6 : 4 * n + 6 = 4 * (n + 1) + 2 := by ring
    obtain ⟨p, Q, hQ, eQ⟩ := led hz
    have s0 := settled n han ((time_mono (by omega)).trans hz)
    have s1 := settled (n + 1) (by omega) hz
    obtain ⟨-, roots⟩ := H.agreed n p Q ⟨B.root⟩ s0 s1 hQ eQ
    obtain ⟨j, y, h1, h2⟩ := ready_casts hc (hBs ▸ hk) (e6 ▸ hz) (e6 ▸ hkr.2.2)
    obtain ⟨a0, a1, a2⟩ := cast_when hc h1 h2
    obtain ⟨X, hX, x1, x2⟩ := caster_finds hc ho (catchUp r) (lookAhead r) 0 h1 h2
    obtain rfl := H.reported n p Q ⟨B.root⟩ s0 s1 hQ eQ _ (caster_up _ _ _ hc h1 h2) X hX
    have there := payload_there (w := r.2.key k) (T := 4 * (n + 1) + 1) hc ho P hB hBs (hg.trans (time_mono (by omega))) out le_rfl hz (e6 ▸ a1) (fun u a b => a2 u ((time_mono (by omega)).trans a) (e6 ▸ b))
    rw [← at_eq (r := r) (by omega)] at there
    have yes := x2.2 (there (roots _ _ (by omega)))
    have hy : y = ⟨k, B.slot, ⟨B.root, B.acPayload.bid.digest, true⟩⟩ := by
      have hyk : y.signer = k := (((event_casts hv (r.2.key k) j).own _ h1).1).trans (r.2.key.symm_apply_apply k)
      unfold reports at x1 yes
      split at yes
      · rename_i hA
        rw [ite_eq_left hA] at x1
        obtain ⟨A, hA, e3, e4⟩ := hA
        have e5 : y.target.root = B.root := congrArg Name.root x1
        obtain rfl : A = B := (sound hc).coherent.1 hA (proposed_held hc hB (by omega)) (e3.trans e5)
        obtain ⟨_, _, _, _, _⟩ := y
        simp_all
      · exact absurd yes (by simp)
    refine ⟨j, hy ▸ ⟨trivial, (cast_event hv h1).1, ?_⟩, a0.trans (by rw [e6])⟩
    obtain ⟨e, he, a, ha, m, hm, hmy⟩ := id h1
    exact ⟨e, he, a, ha, .inl ⟨m, hm, hmy⟩⟩
  · have hlow : time r (4 * (n + 2) + 6) ≤ z := by
      refine le_trans (le_of_eq ?_) hz
      rw [hBs]; unfold time; push_cast; ring
    have hz' := hlow.trans hv'.2.1
    obtain ⟨p, Q, hQ, eQ⟩ := led ((time_mono (by omega)).trans hz')
    have st : ∀ s, a ≤ s → s ≤ n + 2 → (outcome r (catchUp r) (lookAhead r) 0).Settled life a s := fun s h1 h2 => settled s h1 ((time_mono (by omega)).trans hz')
    have all := H.next n p Q ⟨B.root⟩ (st n han (by omega)) (st _ (by omega) (by omega)) hQ eQ
      (fed_of hc ho look_ahead P hB hBs (hg.trans (time_mono (by omega))) ((time_mono (by omega)).trans hz') out (hBs ▸ com))
    obtain ⟨a1, a2⟩ := ready_reads hc hv'.1 hv'.2.1 hv'.2.2
    have a3 : n + 2 < slotAt (step r ((reads r.2).endCut z)) := by
      have hT := lt_of_time (hlow.trans_lt (a2.symm.le.trans_lt (step_time hv a1.1).2))
      unfold slotAt
      omega
    have hshow := H.voted (n + 2) _ (st _ (by omega) le_rfl) all v _ a3 a1 (settled _ (by change a ≤ slotAt (step r _); omega) (slot_reached hc a1 ((Nat.zero_le _).trans_lt a3)))
    obtain ⟨_, h1 | rfl, h2⟩ := on_chain hc hB (st := .full) (ready_honest hv') hshow
    · cases h1
    · exact h2

omit [Nonempty V] in
variable (ep V) in
/-- **Both committees vote for an honest proposal.** -/
theorem honestSlots : HonestSlots ep V := by
  intro hq r hv hd i b hB hr hh cases
  have : Nonempty V := ⟨r.2.key b.proposer⟩
  have hc : Clean r := { valid := hv.1, signed := hv.2, digests := hd, quorum := hq }
  have hf := hc.toFaithful
  obtain ⟨n, hn⟩ : ∃ n, b.slot = n + 1 := Nat.exists_eq_succ_of_ne_zero (proposed_slot_pos hB).ne'
  have t0 : 4 * r.1.ΔAC * (b.slot : Time) = time r (4 * (n + 1)) := by rw [hn]; unfold time; push_cast; ring
  have t1 : 4 * r.1.ΔAC * (b.slot : Time) + r.1.ΔAC = time r (4 * (n + 1) + 1) := by rw [hn]; unfold time; push_cast; ring
  rw [t1] at hh
  -- from the heal point on, for a run that is healthy or that hands over
  have mended : ∀ {gst T : Time} {X : (epbsAdvert ep).Idx}, ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout → Service (epbsAdvert ep) r.2 (lookAhead r) gst T → Quorate r T → healFrom (epbsAdvert ep) r.2 .available X gst ≤ T →
      healFrom (epbsAdvert ep) r.2 .available X gst ≤ 4 * r.1.ΔAC * b.slot → LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X (readyFrom (epbsAdvert ep) r.2 gst) (healFrom (epbsAdvert ep) r.2 .available X gst) → CommitteesVote r b := by
    intro gst T X ht S hQ hle hs led
    obtain ⟨s₀, L⟩ := serviceRun ht S led hle
    obtain ⟨o, a, ha, H⟩ := healed hf hQ L
    rw [t0] at hs
    have h1 := lt_of_time ((ha.2.2.trans hs).trans_lt (time_lt (Nat.lt_succ_self _)))
    have h2 := L.ready.trans (time_mono (r := r) (show 4 * s₀ ≤ 4 * (n + 1) by have := ha.1; omega))
    refine committees_vote hf (L.honest hf) H.takes (fun s h3 h4 => H.settled h3 h4) (n := n) (by omega) (prompt_of_psync S.sync) ?_ (fun h3 => (H.fine n (by omega) h3).2) hB hn (t0 ▸ hr.2.2) hh
    refine le_trans ?_ h2
    change gst ≤ max gst 0 + catchUp r + 1
    linarith [le_max_left gst 0, catchUp_ge (r := r), r.1.ΔAC_pos]
  rcases cases with h | ⟨ht, gst, X, h, led, hle⟩ | ⟨ht, gst, T, X, h, hT, hle, hs, led⟩
  · obtain ⟨hh', _, few, fine⟩ := sleepy_good hf h
    have ho := honest_nonempty hh'
    exact committees_vote hf ho (payloads_get_in hf ho (noneAlone_of hc hh') look_ahead (.inl le_rfl) few) (fun s _ hs => ⟨fun i _ hi => (fine i ((time_mono (by omega)).trans hs)).1, Nat.zero_le _, .inl rfl⟩)
      (Nat.zero_le n) (prompt_of_psync h.1) (time_nonneg _) (fun h3 => (fine n h3).2) hB hn (t0 ▸ hr.2.2) hh
  · exact mended ht (whole (healthy_service h)) (quorate hc h) (hle.trans hr.2.1) hle led
  · exact mended ht (.of_handover rfl (by change 5 ≤ 6; omega) h hT) (quorate_handover hc h hT) hle hs led

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.EpbsRun.honestSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.honestSlots
end
