module
public import ConsensusLeanLayers.Slots.EpbsIncluded
public import ConsensusLeanLayers.Slots.EpbsRunObligations
public import ConsensusLeanLayers.Slots.EpbsShownObligations
import ConsensusLeanLayers.Slots.Certified
import ConsensusLeanLayers.Slots.EpbsAsks
import ConsensusLeanLayers.Slots.EpbsBallots
import ConsensusLeanLayers.Slots.EpbsBlocks
import ConsensusLeanLayers.Slots.EpbsCorrect
import ConsensusLeanLayers.Slots.EpbsGenuine
import ConsensusLeanLayers.Slots.EpbsHealthyProof
import ConsensusLeanLayers.Slots.EpbsFollows
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsLedger
import ConsensusLeanLayers.Slots.EpbsPersists
import ConsensusLeanLayers.Slots.EpbsProposing
import ConsensusLeanLayers.Slots.EpbsReads
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsShows
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLeanLayers.Slots.EpbsSole
import ConsensusLeanLayers.Slots.EpbsVoting
import ConsensusLeanLayers.Slots.EpbsWrites
import ConsensusLeanLayers.Slots.MapFull
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.LocalReadPoint.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.PaymentNonInterference.Main
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.View
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLeanLayers.Slots.EpbsCatchUp

public section

/-! # An honest ePBS proposal gets included: the proof

* **The proposer is a sole leader** of the paper level (`led_proposal`), so once the run has healed
  all voters vote for its block.
* **What all voters of a slot vote for, every ready user sees** once the slot is counted
  (`Healed.sees`).
* **If three quarters of the committee vote, users see it earlier** (`Healed.sees_early`): a node
  that has these votes confirms the place at once, and shows it from then on.

The paper level has this in `Check/EpbsIncluded`. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

omit [Nonempty V] in
private theorem start_eq (n d : Nat) : 4 * r.1.ΔAC * (n : Time) + (d : Time) * r.1.ΔAC = time r (4 * n + d) := by
  unfold time; push_cast; ring

/-! ## The votes -/

/-- **If the honest members vote for a place, all voters do.** -/
private theorem all_vote (hc : Faithful r) {c W η : Time} [Ordered r] (hW : 4 * r.1.ΔAC ≤ W) {s : Nat} {x : Node} (h : VoteFor r s x) : (outcome r c W η).AllVoteFor s (spot r x) := by
  intro v hv
  obtain ⟨k, y, hcast, hs, hvote, -⟩ := vote_is hc hW hv
  obtain ⟨hsend, hrel⟩ := cast_released hc.exec (.inl ⟨y, rfl⟩) hcast
  have m1 : y.signer = r.2.ownKey v := ((event_casts hc.exec v k).own _ hcast).1
  change spot r x ≤ (heardRun r c W η).vote s v
  rw [hvote]
  refine h k _ hrel y rfl ?_ hs ?_
  · change Model.Auth.signed (r.2.ownKey v) _ = Model.Auth.signed y.signer _
    rw [m1]
    rfl
  · rw [m1, show r.2.key (r.2.ownKey v) = v from r.2.key.apply_symm_apply v]
    exact hsend

/-- **Nobody votes for a block before its slot**, and nobody for its payload in its slot. -/
private theorem not_before (hc : Faithful r) (ho : (honest r).Nonempty) {c W η : Time} [Ordered r] (hW : 4 * r.1.ΔAC ≤ W) {s : Nat} {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r) {st : Status} (h : s < b.slot ∨ s = b.slot ∧ st = .full) :
    ¬ ∃ v ∈ (heardRun r c W η).voters s, spot r ⟨b.root, st⟩ ≤ (heardRun r c W η).vote s v := by
  rintro ⟨v, hv, hle⟩
  obtain ⟨k, y, -, -, hvote, A, hA, e, hs, hp⟩ := vote_is hc hW hv
  rw [hvote] at hle
  have s1 : slot (⟨b.root⟩ : Name r) = b.slot := slot_eq hc ⟨hb, rfl⟩
  have s2 : slot (⟨y.target.root⟩ : Name r) = A.slot := slot_eq hc ⟨hA, e⟩
  rcases hle with ⟨e1, hq⟩ | ⟨hlt, -⟩
  · have e1 : (⟨b.root⟩ : Name r) = ⟨y.target.root⟩ := e1
    rw [e1, s2] at s1
    rcases h with h | ⟨h, rfl⟩
    · omega
    · have hq : payload .full = .open ∨ payload .full = payload y.target.status := hq
      rw [hp (by omega)] at hq
      exact hq.elim (fun h => nomatch h) fun h => nomatch h
  · have hlt : (⟨b.root⟩ : Name r) < ⟨y.target.root⟩ := hlt
    have := slot_mono hc ho hlt
    omega

/-- **With less than a quarter of the committee faulty, three quarters vote.** -/
private theorem quarters (hc : Faithful r) [Ordered r] {gst : Time} (h : Consensus.Dynamic.HealthyService (epbsAdvert ep) r.2 gst) {s : Nat} (hs : max gst 0 + catchUp r + 1 ≤ time r (4 * s)) (hz : time r (4 * s + 2) ≤ r.2.horizon)
    (hq : HeadFaultBound ep r s 4 r.2.horizon) : 3 * (committee r (catchUp r) (lookAhead r) 0 s).ncard ≤ 4 * ((heardRun r (catchUp r) (lookAhead r) 0).voters s ∩ committee r (catchUp r) (lookAhead r) 0 s).ncard := by
  have hΔ := r.1.ΔAC_pos
  have c12 := catchUp_ge (r := r)
  have a5 : lookAhead r = 5 * r.1.ΔAC := rfl
  let w := epbsToday r (catchUp r) (lookAhead r) 0
  have full : w.committee s ⊆ w.voters s ∪ w.others s := World.healthyFull (w := w) le_rfl (by change 0 ≤ lookAhead r; linarith)
    (ready_voter hc 0 (by linarith) (by linarith) hz) (fun v t h1 h2 => h.2.1 v t h1 (h2.trans hz)) hs hz
  have hK : w.committee s = (r.2.sel (.c1 s)).map r.2.key.toEmbedding := watched_eq (catchUp r) (lookAhead r) 0 (time_mono (by omega)) (time_lt (T := 4 * s + 2) (by omega))
  have hq : 4 * (w.committee s ∩ r.2.point.faultyAt r.2.horizon).card < (w.committee s).card := by rw [hK]; exact hq
  have sub : w.committee s ⊆ (w.voters s ∩ w.committee s) ∪ (w.committee s ∩ r.2.point.faultyAt r.2.horizon) := by
    intro x hx
    rcases Finset.mem_union.1 (full hx) with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h1, hx⟩)
    · refine Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx, ?_⟩)
      unfold World.others at h1
      rw [ite_eq_left (show w.back ≤ 0 from le_rfl)] at h1
      exact r.2.point.faultyAt_mono (min_le_right _ _) (Finset.mem_inter.1 h1).1
  have h1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  change 3 * (↑(w.committee s) : Set V).ncard ≤ 4 * ((↑(w.voters s) : Set V) ∩ ↑(w.committee s)).ncard
  rw [← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset]
  omega

/-! ## What users see -/

/-- **What the output shows is on the chain that a user reads**, with what it says of the payload. -/
theorem on_chain [Ordered r] (hc : Faithful r) {i : Nat} {b : Beacon (Fintype.card V)} (hB : Proposed ep r i b) {v : V} {u : Time} (h : HonestRead r v u) {st : Status}
    (hs : (display r).Shows v ((reads r.2).endCut u) (spot r ⟨b.root, st⟩)) : ∃ status, (st = .pending ∨ st = status) ∧ OnChain ep r .confirmed v u b status := by
  have hi : HonestCut r v (((epbsSystem ep V).trace r).endCut u) := honestCut_endCut hc.exec h.1 h.2.2.1
  exact onChain_at_of_runExtends ⟨hc.exec, hc.digests⟩ hB h (ancestry hc hi (localReadPoint.held r hc.exec v _ hi) ((shown_read hc hi.1 hi.2).2 hs))

omit [Nonempty V] in
theorem ready_honest {v : V} {z : Time} (h : ReadyRead ep r v z) : HonestRead r v z := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun u a b => h.2.2.2 u ((max_le h.1 ?_).trans a) b⟩
  have : 0 ≤ (epbsSystem ep V).cDur (epbsContract ep) r := mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
  linarith

/-- **What all voters of a slot vote for, every ready user sees** once it has counted the slot. -/
private theorem Healed.sees [Ordered r] (hc : Faithful r) {a s : Nat} (H : Healed r a) (hs : a ≤ s) {C : Spot r} (hC : (outcome r (catchUp r) (lookAhead r) 0).AllVoteFor s C) {v : V} {z : Time} (hz : time r (4 * s + 6) ≤ z) (hv : ReadyRead ep r v z) :
    (display r).Shows v ((reads r.2).endCut z) C := by
  obtain ⟨a1, a2⟩ := ready_reads hc hv.1 hv.2.1 hv.2.2
  have a3 : s < slotAt (step r ((reads r.2).endCut z)) := by
    have hT := lt_of_time (hz.trans_lt (a2.symm.le.trans_lt (step_time hc.exec a1.1).2))
    unfold slotAt
    omega
  exact H.more.voted s C (H.settled hs ((time_mono (by omega)).trans (hz.trans hv.2.1))) hC v _ a3 a1 (H.settled (hs.trans a3.le) (slot_reached hc a1 ((Nat.zero_le s).trans_lt a3)))

/-- **If three quarters of the committee vote for a place, users see it in the first 2 delays of the slot.** Nobody voted for it in the slot before. -/
private theorem Healed.sees_early [Ordered r] (hc : Faithful r) {a s : Nat} (H : Healed r a) (hs : a < s) {C : Spot r} (hC : (outcome r (catchUp r) (lookAhead r) 0).AllVoteFor (s + 1) C)
    (hq : 3 * (committee r (catchUp r) (lookAhead r) 0 (s + 1)).ncard ≤ 4 * ((heardRun r (catchUp r) (lookAhead r) 0).voters (s + 1) ∩ committee r (catchUp r) (lookAhead r) 0 (s + 1)).ncard)
    (new : ¬ ∃ x ∈ (heardRun r (catchUp r) (lookAhead r) 0).voters s, C ≤ (heardRun r (catchUp r) (lookAhead r) 0).vote s x) {v : V} (hz : time r (4 * (s + 1) + 2) ≤ r.2.horizon) (hv : r.2.point.Ready (catchUp r) v (time r (4 * (s + 1) + 2))) :
    ∃ u, time r (4 * (s + 1)) ≤ u ∧ u < time r (4 * (s + 1) + 2) ∧ HonestRead r v u ∧ (display r).Shows v ((reads r.2).endCut u) C := by
  have hx := hc.exec
  have hΔ := r.1.ΔAC_pos
  have c12 := catchUp_ge (r := r)
  have t2 := time_add (r := r) (4 * (s + 1)) 2
  have t4 := time_add (r := r) (4 * s) 4
  have e4 : 4 * s + 4 = 4 * (s + 1) := by ring
  rw [e4] at t4
  push_cast at t2 t4
  have up : ∀ n d, 4 * n + d = 4 * (s + 1) + 2 → s ≤ n → v ∈ (heardRun r (catchUp r) (lookAhead r) 0).up n d := fun n d e hn => by
    refine .inl ⟨⟨show r.2.point.HonestAt v (time r (4 * n + d)) from e ▸ hv.1, fun τ h1 h2 => hv.2 τ (max_le ((time_nonneg _).trans h1) ?_) (h2.trans (le_of_eq (congrArg (time r) e)))⟩, show time r (4 * n + d) ≤ r.2.horizon from e ▸ hz⟩
    have h1 : time r (4 * n) ≤ τ := h1
    have := time_mono (r := r) (show 4 * s ≤ 4 * n by omega)
    linarith
  have fine := H.fine (s + 1) (by omega) hz
  obtain ⟨w, hw, hCw⟩ := (H.more.early s C hs (H.settled hs.le ((time_mono (by omega)).trans hz)) fine.1.1.toOnTime hC hq v (up s 6 (by omega) le_rfl) (up (s + 1) 2 rfl (Nat.le_succ s))).resolve_left new
  obtain ⟨d, hd, hw'⟩ := mem_all hw
  obtain ⟨k, hk, hks, m, hm, hdm, x, hx', rfl⟩ := mem_quick.1 hw'
  have hlt := finds_time hks hx'
  have hlow : time r (4 * (s + 1)) ≤ evtTime r k := start_of_slot (Family.cutTime_succ_mem hx hk).1 hks.ge
  have h0 := (time_nonneg _).trans hlow
  have hhor := hlt.le.trans hz
  have hr : r.2.point.Ready (10 * r.1.ΔAC) v (evtTime r k) := ⟨fun hf => hv.1 (r.2.point.faultyAt_mono hlt.le hf), fun τ h1 h2 => hv.2 τ (max_le ((le_max_left _ _).trans h1) (by
    have := (le_max_right _ _).trans h1
    linarith)) (h2.trans hlt.le)⟩
  obtain ⟨a1, a2⟩ := awake_reads hc le_rfl h0 hhor hr
  have hi := a1.1
  have st := step_time hx hi
  rw [a2] at st
  have s1 := lt_of_time (hlow.trans_lt st.2)
  have s2 := lt_of_time (st.1.trans_lt hlt)
  have e : slotAt (step r ((reads r.2).endCut (evtTime r k))) = s := by unfold slotAt; omega
  have e' : step r ((reads r.2).endCut (evtTime r k)) / 4 = s + 1 := by omega
  refine ⟨_, hlow, hlt, ⟨h0, hhor, hr.1, fun τ h1 h2 => hr.2 τ ((max_le h0 (by linarith)).trans h1) h2⟩, H.more.shows v _ _ C (by change a < slotAt (step r _); rw [e]; exact hs) (by change Outcome.Settled _ 1 a (slotAt (step r _)); rw [e]; exact H.settled hs.le ((time_mono (by omega)).trans hz)) a1 ?_ hCw⟩
  change _ ∈ (quick r).all v _ ∧ (_ ∨ _ = step r _ / 4 ∧ _ ∈ (moments r).writes (quick r) v _)
  rw [show slotAt ((moments r).time ((reads r.2).endCut (evtTime r k))) + 1 = s + 1 from congrArg Nat.succ e]
  refine ⟨hw, .inr ⟨e'.symm, ?_⟩⟩
  rw [writes_is hc v hi e']
  have hin : write m (s + 1) d x ∈ done r v (s + 1) d ((reads r.2).endCut (evtTime r k)) := mem_done.2 ⟨k, event_lt_endCut hk le_rfl, hks, m, hm, by
    unfold gives
    rw [ite_eq_left hdm, hx']
    rfl⟩
  rcases hd with rfl | rfl
  · exact List.mem_append_left _ hin
  · exact List.mem_append_right _ hin

/-! ## All together -/

/-- A run that has healed by time `t`, on paper. -/
private theorem HealedBy.run (hc : Clean r) {s : Nat} (h : HealedBy r (time r (4 * s))) (hz : time r (4 * s) ≤ r.2.horizon) : ∃ _ : Ordered r, ∃ a, a + 1 < s ∧ Healed r a ∧ ∃ gst, Consensus.Dynamic.HealthyService (epbsAdvert ep) r.2 gst ∧ max gst 0 + catchUp r + 1 ≤ time r (4 * s) := by
  obtain ⟨ht, gst, X, h, led, hle⟩ := h
  obtain ⟨s₀, L⟩ := serviceRun ht (whole (healthy_service h)) led (hle.trans hz)
  obtain ⟨o, a, ha, H⟩ := healed hc.toFaithful (quorate hc h) L
  have h1 := lt_of_time ((ha.2.2.trans hle).trans_lt (time_lt (Nat.lt_succ_self _)))
  exact ⟨o, a, by omega, H, gst, healthy_service h, (show max gst 0 + catchUp r + 1 ≤ time r (4 * s₀) from L.ready).trans (time_mono (by have := ha.1; omega))⟩

/-- **What users see of the block of an honest proposer.** -/
private theorem proposal_included (hc : Clean r) {i : Nat} {b : Beacon (Fintype.card V)} (hB : Proposed ep r i b) (hr : ReadyRead ep r (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot))
    (hh : r.2.point.HonestAt (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot + r.1.ΔAC)) : Included r b := by
  have hf := hc.toFaithful
  have hΔ := r.1.ΔAC_pos
  have ha := look_ahead (r := r)
  have h0 : 0 < b.slot := by
    obtain ⟨htick, o, ho, item, hm, ha, -⟩ := hB
    exact (released_proposer_item_tick ⟨i, .inl htick, ho⟩ hm ha).1
  have hb := proposed_held hf hB h0
  obtain ⟨n, hn⟩ : ∃ n, b.slot = n + 1 := ⟨b.slot - 1, by omega⟩
  have t0 : 4 * r.1.ΔAC * (b.slot : Time) = time r (4 * (n + 1)) := by rw [hn]; simpa using start_eq (r := r) (n + 1) 0
  have t1 : time r (4 * (n + 1)) + r.1.ΔAC = time r (4 * (n + 1) + 1) := by rw [time_add]; push_cast; ring
  have t : ∀ d : Nat, time r (4 * (n + 1)) + (d : Time) * r.1.ΔAC = time r (4 * (n + 1) + d) := fun d => (time_add _ _).symm
  have t2 := t 2
  have t4 := t 4
  have t6 := t 6
  have t10 := t 10
  push_cast at t2 t4 t6 t10
  rw [t0] at hr hh
  rw [t1] at hh
  -- all vote for the block
  have led : ∀ [Ordered r] {a : Nat}, Healed r a → a ≤ n → time r (4 * (n + 1) + 1) ≤ r.2.horizon → (outcome r (catchUp r) (lookAhead r) 0).AllVoteFor (n + 1) (spot r ⟨b.root, .pending⟩) := by
    intro _ a H han hz x hx
    have hz' := (time_mono (r := r) (show 4 * n + 2 ≤ 4 * (n + 1) + 1 by omega)).trans hz
    obtain ⟨p, Q, hQ, e⟩ := led_proposal hf (W := lookAhead r) (η := 0) hB hn hr.2.2 hz hh (H.fine n han hz').2
    exact (e ▸ H.more.led n p Q (H.settled han hz') hQ x hx).ge
  have block : ∀ {v u}, HonestRead r v u → ∀ [Ordered r], (display r).Shows v ((reads r.2).endCut u) (spot r ⟨b.root, .pending⟩) → ∃ status, OnChain ep r .confirmed v u b status := fun h _ hs => (on_chain hf hB h hs).imp fun _ h => h.2
  have full : ∀ {v u}, HonestRead r v u → ∀ [Ordered r], (display r).Shows v ((reads r.2).endCut u) (spot r ⟨b.root, .full⟩) → OnChain ep r .confirmed v u b .full := fun h _ hs => by
    obtain ⟨_, h1 | rfl, h2⟩ := on_chain hf hB h hs
    · cases h1
    · exact h2
  constructor
  all_goals
    intro t'
    change _
    simp only [t', t0]
  · intro H z hz v hv
    rw [t6] at hz
    obtain ⟨o, a, has, H, -⟩ := H.run hc (hr.2.1)
    have hz' := hz.trans hv.2.1
    exact block (ready_honest hv) (H.sees hf (by omega) (led H (by omega) ((time_mono (by omega)).trans hz')) ((time_mono (by omega)).trans hz) hv)
  · intro hs z hz v hv
    rw [t6] at hz
    have hz' := hz.trans hv.2.1
    obtain ⟨hn', _, few, fine⟩ := sleepy_good hf hs
    obtain ⟨⟨-, -, live, -⟩, -⟩ := users_see hf (honest_nonempty hn') (noneAlone_of hc hn') ha (.inl le_rfl) few
    obtain ⟨p, Q, hQ, e⟩ := led_proposal hf (W := lookAhead r) (η := 0) hB hn hr.2.2 ((time_mono (by omega)).trans hz') hh (fine n ((time_mono (by omega)).trans hz')).2
    obtain ⟨a1, a2⟩ := ready_reads hf hv.1 hv.2.1 hv.2.2
    have a3 : n + 1 < (display r).slot ((reads r.2).endCut z) := by
      have hT := lt_of_time (hz.trans_lt (a2.symm.le.trans_lt (step_time hf.exec a1.1).2))
      change n + 1 < slotAt _
      unfold slotAt
      omega
    have good : ∀ m, time r (4 * m + 2) ≤ r.2.horizon → ((quick r).either (outcome r (catchUp r) (lookAhead r) 0)).Settled ep.k 0 m := fun m hm => ⟨fun i _ hi => (fine i ((time_mono (by omega)).trans hm)).1, Nat.zero_le _, .inl rfl⟩
    exact block (ready_honest hv) (e ▸ live n p Q (good n ((time_mono (by omega)).trans hz')) hQ trivial v _ a3 a1 (good _ (slot_reached hf a1 (by omega))))
  · intro H hq v hv
    rw [t2] at hv ⊢
    obtain ⟨o, a, has, H, gst, hS, hs⟩ := H.run hc (hr.2.1)
    have ho : (honest r).Nonempty := service_honest hf (whole hS) (hs.trans hr.2.1)
    rw [hn] at hq
    -- the heal point is counted before the slot starts
    obtain ⟨u, u1, u2, u3, u4⟩ := H.sees_early hf (s := n) (by omega) (led H (by omega) ((time_mono (by omega)).trans hv.2.1)) (quarters hf hS hs hv.2.1 hq) (not_before hf ho ha hb (.inl (by omega))) hv.2.1 hv.2.2
    exact ⟨u, u1, u2, u3, block u3 u4⟩
  · intro H hvote hq v hv
    rw [t4] at H ⊢
    rw [t6] at hv ⊢
    rw [hn] at hvote hq
    have hz : time r (4 * (n + 1 + 1) + 2) ≤ r.2.horizon := hv.2.1
    obtain ⟨o, a, has, H, gst, hS, hs⟩ := HealedBy.run hc (s := n + 1 + 1) H ((time_mono (by omega)).trans hz)
    have ho : (honest r).Nonempty := service_honest hf (whole hS) (hs.trans ((time_mono (by omega)).trans hz))
    obtain ⟨u, u1, u2, u3, u4⟩ := H.sees_early hf (s := n + 1) (by omega) (all_vote hf ha hvote) (quarters hf hS hs hz hq) (not_before hf ho ha hb (.inr ⟨hn.symm, rfl⟩)) hz hv.2.2
    exact ⟨u, u1, u2, u3, full u3 u4⟩
  · intro H hvote z hz v hv
    rw [t4] at H
    rw [t10] at hz
    rw [hn] at hvote
    have hz' := hz.trans hv.2.1
    obtain ⟨o, a, has, H, -⟩ := HealedBy.run hc (s := n + 1 + 1) H ((time_mono (by omega)).trans hz')
    exact full (ready_honest hv) (H.sees hf (s := n + 1 + 1) (by omega) (all_vote hf ha hvote) hz hv)

omit [Nonempty V] in
variable (ep V) in
/-- **An honest proposal gets included.** -/
theorem proposalIncluded : ProposalIncluded ep V := fun hq r hv hd _ b hB hr hh =>
  have : Nonempty V := ⟨r.2.key b.proposer⟩
  proposal_included { valid := hv.1, signed := hv.2, digests := hd, quorum := hq } hB hr hh

omit [Nonempty V] in
variable (ep V) in
/-- **None of this is up to the payload committee.** -/
theorem notUpToCommittee : NotUpToCommittee ep V :=
  ⟨Consensus.Layers.Slots.epbsCorrect, proposalIncluded ep V, payment_non_interference ep⟩

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.EpbsRun.proposalIncluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.proposalIncluded

/-- info: 'Consensus.Layers.Slots.EpbsRun.notUpToCommittee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.notUpToCommittee
end
