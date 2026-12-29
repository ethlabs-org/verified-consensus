module
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsRunFinal
public import ConsensusLeanLayers.Slots.EpbsRunRecovery
public import ConsensusLeanLayers.Slots.EpbsClock
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLeanLayers.Check.EpbsFinality
import ConsensusLeanLayers.Check.TodayFinalityProof
import ConsensusLeanLayers.Slots.EpbsAsks
import ConsensusLeanLayers.Slots.EpbsBacked
import ConsensusLeanLayers.Slots.EpbsBackedRuns
import ConsensusLeanLayers.Slots.EpbsCatchUp
public import ConsensusLeanLayers.Slots.EpbsFinality
import ConsensusLeanLayers.Slots.EpbsGrowing
import ConsensusLeanLayers.Slots.EpbsHeard
import ConsensusLeanLayers.Slots.EpbsHealthyProof
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsLedger
import ConsensusLeanLayers.Slots.EpbsReads
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsRunRecoveryProof
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Chain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Finalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # The final ledger of today's ePBS engine grows: the proof

* **The run on paper grows** (`growing`), and it is renewed before the heal point (`renews`).
* **The leaders are there**: one after the renewal, and after the submission some that are in
  time (`LedTimely.come`, `led_block`). So the block of the first of these is final at
  every node that has the block of a late one (`TodayEpbsQuick.finalizes_backed`).
* **Every honest node has that block** a delay after the start of its slot
  (`TodayEpbsQuick.leader_there`), also if it votes early (`early_received`).
* **A good slot comes before them**, whose payload has the transaction or builds on one that does.
  All vote for it in the next slot, so the leaders build on it (`final_payload`).
* **The user reads it** below the finalized block of the node. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **When a ready reader reads, its node has all that it had at a step before**, and what was final then is final. -/
theorem reads_later [Ordered r] (hc : Faithful r) {v : V} {T : Nat} {t : Time} (hv : ReadyRead ep r v t) (hle : time r T ≤ t) :
    let i := ((epbsSystem ep V).trace r).endCut t
    Good (r := r) (r.2.cutTime i) (cutAt r v i) ∧ Later (EpbsRun.at r v T) (cutAt r v i) ∧ (knows r v T).root ≤ (cutAt r v i).root := by
  intro i
  have hv' := hc.exec
  have hi : HonestCut r v i := hv.honestEndCut
  have g : Good (r := r) (r.2.cutTime i) (cutAt r v i) := good_atCut hv' hi.1 (cutTime_pos hv' hi.1) (fun k hk => cutTime_up hv' (i := k + 1) hk hi.1) hi.2
  have hcut : cut r T ≤ i := by
    refine Nat.le_findGreatest List.countP_le_length ?_
    change r.2.cutTime (cut r T) ≤ t
    rcases e : cut r T with _ | k
    · exact hv.1
    have hk : k < cut r T := by omega
    have he := List.getElem?_eq_getElem (hk.trans_le List.countP_le_length)
    refine (evtTime_of_getElem he).trans_le (le_trans ?_ hle)
    exact ((lt_cut hv' he).1 hk).elim le_of_lt fun h => h.1.le
  have hF := fun j => (Goldilocks.Store.cache_invariants _ _ _ _ (reachable_atCut (r := r) v j)).1
  suffices h : Later (EpbsRun.at r v T) (cutAt r v i) ∧ (EpbsRun.at r v T).fg.F ∈ (EpbsRun.at r v T).fg.tree from ⟨g, h.1, h.1.root_le g.honest (hF i) h.2⟩
  rcases at_cases (r := r) v T with ⟨h1, he⟩ | ⟨-, e⟩
  · -- it voted early, so in an event before time `T`
    obtain ⟨k, j, _, _, E⟩ := early_of hv' he
    obtain ⟨ev, hev, -, ht, -⟩ := call_event hv' E.entry
    have hk : k < cut r T := (lt_cut hv' hev).2 (.inl (ht ▸ E.before.trans_eq (by rw [show 4 * (T / 4) + 1 = T by omega])))
    exact ⟨(E.upto hv' (hk.trans_le hcut)).1, (Goldilocks.Store.cache_invariants _ _ _ _ (E.is ▸ (good_call hc E.entry E.call E.honest).1).fine.reach).1⟩
  · rw [e]
    exact ⟨later_cuts hv' v hcut, hF (cut r T)⟩

omit [Nonempty V] in
/-- The leaders for the final ledger serve the available one too. -/
theorem led_available {X : ℕ+} {a b z : Time} (h : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .final X a z) (hb : b + ((3 * ep.fgSlots : Nat) : Time) * (4 * r.1.ΔAC) ≤ z) (hz : z ≤ r.2.horizon) :
    LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X a b := by
  have e : ((epbsAdvert ep).progress .final X).len = (X : Nat) + 3 * ep.fgSlots := by
    change (X : Nat) + max 0 (max ep.fgSlots (max (2 * ep.fgSlots) (max (3 * ep.fgSlots) 0))) = _
    omega
  intro t h0 h1 _
  have h1 : t + ((X : Nat) : Time) * (4 * r.1.ΔAC) ≤ b := h1
  have h2 : t + (((epbsAdvert ep).progress .final X).len : Time) * (4 * r.1.ΔAC) ≤ z := by
    rw [e]
    push_cast at hb ⊢
    linarith
  obtain ⟨u, h3, h4, h5⟩ := h t h0 h2 (h2.trans hz)
  refine ⟨u, h3, h4, fun j hj => ?_⟩
  obtain rfl := List.mem_singleton.1 hj
  exact h5 0 (.head _)

/-- **What a healthy run gives for finality**: from a slot `a` on that comes in time, leaders' blocks become final, all nodes get them, and leaders build on each other. -/
theorem ripe (hc : Faithful r) (hQ : Quorate r) {X : ℕ+} {gst : Time} {s₀ : Nat} (L : ServiceRun r X gst s₀ r.2.horizon) : ∃ _ : Ordered r, ∃ a, InTime r X gst s₀ a ∧
    (∀ s ≥ s₀, time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (catchUp r) (lookAhead r) 0 s) ∧
    (∀ z, time r z ≤ r.2.horizon → Today.Finalizes (outcome r (catchUp r) (lookAhead r) 0) (heardRun r (catchUp r) (lookAhead r) 0) (record r) (knows r) (votes r) s₀ a z) ∧
    (∀ s ≥ a, time r (4 * s + 5) ≤ r.2.horizon → ∀ p Q, (outcome r (catchUp r) (lookAhead r) 0).onlyLeader s p Q → ∀ v ∈ (run r (catchUp r) (lookAhead r) 0).up s 5, Q.block ∈ (run r (catchUp r) (lookAhead r) 0).has v (4 * s + 5)) ∧
    ∀ s ≥ a, ∀ s' > s, time r (4 * s' + 2) ≤ r.2.horizon → ∀ p Q p' Q', (outcome r (catchUp r) (lookAhead r) 0).onlyLeader s p Q → (outcome r (catchUp r) (lookAhead r) 0).onlyLeader s' p' Q' → Q.block ≤ Q'.block := by
  obtain ⟨o, R, some', few, fine, H, a, ha, hren⟩ := renews hc hQ L
  have off := decided_few hc hQ
  have ho := L.honest hc
  obtain ⟨j, N, hN⟩ := TodayEpbsQuick.renewal hren
  have S := TodayEpbsQuick.setting_renewed R some' few off hren
  refine ⟨o, a, ha, fine, fun z hz => ?_, fun s hs hz p Q hQ v hv => ?_, fun s hs s' hs' hz p Q p' Q' hQ hQ' => ?_⟩
  · exact TodayEpbsQuick.finalizes_backed R some' few off (rules hc) (heard_tied hc ho hQ.faulty (catchUp r) look_ahead (.inl le_rfl)) (heard_backed (growing hc ho hQ L hz)) hren
  · exact TodayEpbsQuick.leader_there R S hN hs (fun i h1 h2 => (fine i h1 ((time_mono (by omega)).trans hz)).1) hQ hv (early_received hc (catchUp r) (lookAhead r) 0)
  · exact TodayEpbsQuick.leaders_chain R S hN hs hs' (fun i h1 h2 => (fine i h1 ((time_mono (by omega)).trans hz)).1) hQ (by rw [hQ'.1.1]; rfl)

/-- The certified timeout is long enough. -/
theorem two_of_three {ep : EpbsParams} (h : 3 * ep.fgSlots ≤ ep.timeout) : 2 * ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout := by
  have := ep.two_le_fgSlots
  omega

omit [Nonempty V] in
/-- **The certified pattern of leaders** is one way to be led in time, if two of its distances fit into a timeout. -/
theorem led_timely (h2 : 2 * ep.fgSlots ≤ ep.timeout) {X : ℕ+} {gst : Time} (h : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .final X (readyFrom (epbsAdvert ep) r.2 gst) r.2.horizon) : LedTimely r (3 * ep.fgSlots) X gst := by
  have hf := ep.two_le_fgSlots
  let p : Pattern := ⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩
  have hp : p.span = 3 * ep.fgSlots := by
    simp only [Pattern.span, p, List.foldr_cons, List.foldr_nil]
    omega
  have h : PatternRecurrence r.2.point r.2.key (fun s => r.2.sel (.proposer s)) ⟨4 * r.1.ΔAC, Int.mul_pos (by decide) r.1.ΔAC_pos⟩ ⟨p, X, 1⟩ (delays r.2 (epbsAdvert ep).params.catchUp) (readyFrom (epbsAdvert ep) r.2 gst) r.2.horizon := h
  have h := h.ledInTime (c := ep.fgSlots) (δ := ep.timeout) ((ProtocolBlocks.timelyLeaders_four (by omega) h2).mono fun j hj => ⟨hj, by
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hj
    change j + 1 ≠ p.span
    omega⟩)
  change LedInTime _ _ _ _ _ _ p.span _ _ _ _ _ at h
  rwa [hp] at h

omit [Nonempty V] in
/-- The leaders for the final ledger serve the available one too, until a window before the end of the run. -/
theorem LedTimely.available {L : Nat} {X : ℕ+} {gst b : Time} (h : LedTimely r L X gst) (hb : b + (L : Time) * (4 * r.1.ΔAC) ≤ r.2.horizon) :
    LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X (readyFrom (epbsAdvert ep) r.2 gst) b := by
  have h' := LedInTime.single h
  intro t h0 h1 h2
  refine h' t h0 (le_trans h1 ?_) h2
  change b ≤ min r.2.horizon r.2.horizon - (L : Time) * (4 * r.1.ΔAC)
  rw [min_self]
  linarith

omit [Nonempty V] in
/-- **Leaders in time come after every time** at which users are ready, in slots. -/
private theorem LedTimely.come {L : Nat} {X : ℕ+} {gst t : Time} (h : LedTimely r L X gst) (h0 : max (readyFrom (epbsAdvert ep) r.2 gst) 0 ≤ t) (hz : t + (((X : Nat) + L : Nat) : Time) * (4 * r.1.ΔAC) ≤ r.2.horizon) :
    ∃ n O, t < time r (4 * (n + 1)) ∧ time r (4 * (n + 1)) ≤ t + ((X : Nat) : Time) * (4 * r.1.ΔAC) ∧ Today.Timely O ep.fgSlots ep.timeout ∧ (∀ j ∈ O, j ≤ L) ∧ ∀ j ∈ O, LedIn r (n + j) := by
  let G : TimeGrid := ⟨4 * r.1.ΔAC, Int.mul_pos (by decide) r.1.ΔAC_pos⟩
  have et : ∀ j : Nat, G.slotTime j = time r (4 * j) := fun j => by
    change (j : Time) * (4 * r.1.ΔAC) = ((4 * j : Nat) : Time) * r.1.ΔAC
    push_cast
    ring
  obtain ⟨u, h1, h2, hT⟩ := h t h0 hz hz
  have h1 : t < G.slotTime u := h1
  have h2 : G.slotTime u ≤ t + ((X : Nat) : Time) * (4 * r.1.ΔAC) := h2
  rw [et] at h1 h2
  obtain ⟨n, rfl⟩ : ∃ n : Nat, u = n + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    have := (le_max_right _ 0).trans_lt (h0.trans_lt h1)
    simp [time] at this)
  refine ⟨n, _, h1, h2, ⟨hT.first, hT.served⟩, fun j hj => hj.1.1, fun j hj => ?_⟩
  have h3 : HonestReadyIn r.2.point r.2.key (fun s => r.2.sel (.proposer s)) (n + 1 + j) (catchUp r) (G.slotTime (n + 1 + j)) (((1 : Nat) : Time) * r.1.ΔAC) := hj.2
  rw [et, show n + 1 + j = n + j + 1 from Nat.add_right_comm n 1 j] at h3
  exact ledIn_iff.2 h3

/-- **What is submitted is in a payload that is final at every ready reader** in time, if good slots recur and leaders come. `led_timely` has the certified pattern of leaders. The good slots may stop 7 delays before the user reads. -/
theorem final_payload (hc : Faithful r) (hQ : Quorate r) (ht : ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) {X N : ℕ+} {L : Nat} {gst : Time} (h : Consensus.Dynamic.HealthyService (epbsAdvert ep) r.2 gst)
    (hled : LedTimely r L X gst)
    {start b : Time} (good : GoodSlotsOn r.2 N start b) (hs : start ≤ healFrom (epbsAdvert ep) r.2 .final X gst) {x : Tx} {t t' : Time} (hx : r.2.point.SubmittedToSome x t)
    (hle : max t (healFrom (epbsAdvert ep) r.2 .final X gst) + r.1.ΔAC + delays r.2 (4 * ((N : Nat) + X + L) + 3) ≤ t') (hz : t' ≤ r.2.horizon) (hb : t' ≤ b + 7 * r.1.ΔAC) {v : V} (hv : r.2.point.Ready (catchUp r) v t') :
    ReadyRead ep r v t' ∧ ∃ A ∈ HonestBlocks r, A.slot ≠ 0 ∧ x ∈ decodeTxs A.acPayload.bid.digest ∧
      RunExtends r ⟨A.root, .full⟩ ⟨(Reads.atCut r v (((epbsSystem ep V).trace r).endCut t')).node.fg.F.root, .pending⟩ := by
  have hΔ := r.1.ΔAC_pos
  set m := ep.fgSlots with hm
  have hfg : 6 + ep.fgDelay ≤ 4 * m ∧ 7 ≤ 4 * m := by
    have h2 := ep.two_le_fgSlots
    have e : (ep.fgDelay : Nat) = 4 * ep.fgSlots - 6 := rfl
    omega
  set heal := healFrom (epbsAdvert ep) r.2 .final X gst with hheal
  have eh : healFrom (epbsAdvert ep) r.2 .available X gst = heal := rfl
  change max t heal + r.1.ΔAC + ((4 * ((N : Nat) + X + L) + 3 : Nat) : Time) * r.1.ΔAC ≤ t' at hle
  have t1 := le_max_left t heal
  have t2 := le_max_right t heal
  have e1 : ((4 * ((N : Nat) + X + L) + 3 : Nat) : Time) * r.1.ΔAC = ((N : Nat) : Time) * (4 * r.1.ΔAC) + ((X : Nat) : Time) * (4 * r.1.ΔAC) + (L : Time) * (4 * r.1.ΔAC) + 3 * r.1.ΔAC := by
    push_cast
    ring
  have p1 : 0 ≤ ((X : Nat) : Time) * (4 * r.1.ΔAC) := Int.mul_nonneg (Int.natCast_nonneg _) (by linarith)
  have p3 : 1 * (4 * r.1.ΔAC) ≤ ((X : Nat) : Time) * (4 * r.1.ΔAC) := mul_le_mul_of_nonneg_right (by exact_mod_cast X.pos) (by linarith)
  have p0 : 0 ≤ ((N : Nat) : Time) * (4 * r.1.ΔAC) := Int.mul_nonneg (Int.natCast_nonneg _) (by linarith)
  have p2 : 0 ≤ (L : Time) * (4 * r.1.ΔAC) := Int.mul_nonneg (Int.natCast_nonneg _) (by linarith)
  rw [e1] at hle
  -- the run is renewed before the heal point
  obtain ⟨s₀, S⟩ : ∃ s₀, ServiceRun r X gst s₀ r.2.horizon := serviceRun ht (whole h) (eh ▸ hled.available (b := heal) (by linarith)) (by rw [eh]; linarith)
  obtain ⟨o, a, ⟨ha₀, ha₁, ha₂⟩, fine, fin, there, -⟩ := ripe hc hQ S
  rw [Today.resetSlots_eq] at ha₁
  have by_heal' : ∀ {n}, 4 * s₀ ≤ n → n ≤ 4 * s₀ + 24 * ep.k + 20 * ep.timeout + 36 * (X : Nat) + 60 → time r n ≤ heal := fun {n} h1 h2 => by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact eh ▸ by_heal S (by omega)
  have hready := ready_le S.ready
  have c12 := catchUp_ge (r := r)
  have g1 := le_max_left gst 0
  have g2 := le_max_right gst 0
  -- a leader after the renewal
  obtain ⟨n₁, p₁, Q₁, b1, b2, b3, -⟩ := (brings (W := lookAhead r) (η := 0) hc (by decide) (a := a) S.led (S.ready.trans (time_mono (by omega))) S.reached (fun s hs hh => (fine s (by omega) hh).2)).next le_rfl
    (eh ▸ by_heal' (by omega) (by omega))
  -- a good slot after the submission
  obtain ⟨o', a', ⟨-, ha₁', ha₂'⟩, H⟩ := healed hc hQ S
  have hΔ3 : (0 : Time) ≤ 3 * r.1.ΔAC := by linarith
  have h0 : 0 ≤ heal := (time_nonneg _).trans (by_heal' (n := 4 * s₀) le_rfl (by omega))
  have h4 : 4 ≤ L := by
    obtain ⟨_, O, -, -, hT, top, -⟩ := hled.come (t := heal) (max_le (ready_heal .final X gst) h0) (by push_cast; linarith)
    obtain ⟨m₁, -, m₂, i₂, g3, g4, -⟩ := hT.served
    have := top m₂ i₂
    have := ep.two_le_fgSlots
    omega
  have p4 : (4 : Time) * (4 * r.1.ΔAC) ≤ (L : Time) * (4 * r.1.ΔAC) := mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (by linarith)
  obtain ⟨n₀, d1, d2, d3⟩ := good_slot_comes good (q := max t heal + 3 * r.1.ΔAC) (max_le (by linarith) (by linarith)) (by linarith) (by linarith)
  have ha' : a' ≤ n₀ := by
    have := lt_of_time ((eh ▸ ha₂').trans_lt (by linarith : heal < time r (4 * (n₀ + 1))))
    omega
  -- the leaders, after it
  obtain ⟨n, O, c1, c2, hT, top, c3⟩ := hled.come (t := time r (4 * (n₀ + 1)))
    (max_le (by rw [ready_eq]; linarith [by_heal' (n := 4 * s₀) le_rfl (by omega)]) (time_nonneg _)) (by push_cast; linarith)
  have hn₀ : n₀ + 1 ≤ n := by have := lt_of_time c1; omega
  have hsep : n₁ + ep.timeout ≤ n := by
    have := lt_of_time ((by_heal' (n := 4 * (n₁ + ep.timeout)) (by omega) (by omega)).trans_lt (by linarith : heal < time r (4 * (n + 1))))
    omega
  -- the block of each arrives a delay after its slot began
  have hend : time r (4 * (n + L) + 5) ≤ t' := by
    have e : time r (4 * (n + L) + 5) = time r (4 * (n + 1)) + (L : Time) * (4 * r.1.ΔAC) + r.1.ΔAC := by
      unfold time
      push_cast
      ring
    rw [e]
    linarith
  have hlast : time r (4 * (n + L) + 5) ≤ r.2.horizon := hend.trans hz
  have led : ∀ j, ∃ p Q, j ∈ O → (outcome r (catchUp r) (lookAhead r) 0).onlyLeader (n + j) p Q := fun j => by
    by_cases hj : j ∈ O
    · have := top j hj
      obtain ⟨p, Q, q, -⟩ := led_block (W := lookAhead r) (η := 0) hc (n := n + j) ((time_mono (by omega)).trans hlast) (c3 j hj) (fine _ (by omega) ((time_mono (by omega)).trans hlast)).2
      exact ⟨p, Q, fun _ => q⟩
    · exact ⟨p₁, Q₁, fun h => absurd h hj⟩
  choose p Q q1 using led
  obtain ⟨-, M, hM, key⟩ := fin (4 * (n + L + 1)) ((time_mono (by omega)).trans hlast) n₁ n m L O p₁ Q₁ p Q le_rfl hT top hfg.1 hfg.2 b1 hsep
    (fun i h1 h2 => (fine i h1 ((time_mono (by omega)).trans hlast)).1) b3 q1
  have hML := top M hM
  have hendM : time r (4 * (n + M) + 5) ≤ t' := (time_mono (by omega)).trans hend
  have hlastM := hendM.trans hz
  -- the reader's node has the last of the blocks that count
  have hv : r.2.point.Ready (catchUp r) v t' := hv
  have hup : v ∈ (run r (catchUp r) (lookAhead r) 0).up (n + M) 5 := by
    have h2 : max gst 0 ≤ time r (4 * (n + M) + 0) := by linarith [time_mono (r := r) (show 4 * s₀ ≤ 4 * (n + M) + 0 by omega)]
    refine .inl ⟨⟨fun hf => hv.1 (r.2.point.faultyAt_mono hendM hf), fun u a' b => ?_⟩, hlastM⟩
    have b : u ≤ time r (4 * (n + M) + 5) := b
    exact h.2.1 v u (h2.trans a') (b.trans hlastM) fun hf => hv.1 (r.2.point.faultyAt_mono (b.trans hendM) hf)
  have key := (key M hM le_rfl).2 v _ (there _ (by omega) hlastM _ _ (q1 M hM) v hup)
  -- the first one builds on the payload of the good slot
  have st : ∀ s, a' ≤ s → s ≤ n + 1 → (outcome r (catchUp r) (lookAhead r) 0).Settled 1 a' s := fun s h1 h2 => H.settled h1 ((time_mono (by omega)).trans hlast)
  obtain ⟨B, F⟩ := H.fill n₀ ha' ((time_mono (by omega)).trans hlast) d3
  obtain ⟨p₀, Q₀, f1, f2⟩ := F.led
  have on := H.takes.ahead (n₀ + 2) _ n _ _ (st _ (by omega) (by omega)) (H.takes.next n₀ p₀ Q₀ ⟨B.root⟩ (st _ ha' (by omega)) (st _ (by omega) (by omega)) f1 f2 F.fed) (by omega) (st _ (by omega) (by omega)) (st _ (by omega) le_rfl) (by simpa using q1 0 hT.first)
  have R : ReadyRead ep r v t' := ⟨(time_nonneg _).trans hendM, hz, hv⟩
  refine ⟨R, ?_⟩
  obtain ⟨-, -, le⟩ := reads_later hc R hendM
  have le := (on.trans key).trans le
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ (reachable_atCut (r := r) v (((epbsSystem ep V).trace r).endCut t'))).1
  obtain ⟨A, g1, g2, -, g3, g4⟩ := F.good.full ⟨hc.exec, hc.digests⟩ F.honest (by have := F.slot; omega) F.binds (x := x) ⟨t, hx, by
    rw [F.slot, show 4 * r.1.ΔAC * ((n₀ + 1 : Nat) : Time) = time r (4 * (n₀ + 1)) by unfold time; push_cast; ring]
    linarith⟩ (ancestry (x := ⟨B.root, .full⟩) (y := ⟨(Reads.atCut r v (((epbsSystem ep V).trace r).endCut t')).node.fg.F.root, .pending⟩) hc R.honestEndCut ⟨_, hF, rfl⟩ le)
  exact ⟨A, g1, g2, g3, g4⟩

/-- **Transactions reach the final ledger** of every ready reader from the heal point on. -/
theorem final_live (hc : Faithful r) (hQ : Quorate r) (ht : ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) {X N : ℕ+} {L : Nat} {gst : Time} (h : Consensus.Dynamic.HealthyService (epbsAdvert ep) r.2 gst)
    (hled : LedTimely r L X gst) (good : GoodSlotsOn r.2 N (readyFrom (epbsAdvert ep) r.2 gst) r.2.horizon) :
    (reads r.2).TxLive (delays r.2 (epbsAdvert ep).params.catchUp) .finalized (healFrom (epbsAdvert ep) r.2 .final X gst) (delays r.2 (4 * ((N : Nat) + X + L) + 3)) := by
  intro x t t' hx hle hz v hv
  obtain ⟨R, A, hA, h0, hxA, hF⟩ := final_payload hc hQ ht h hled good (ready_heal .final X gst) hx hle hz (hz.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) r.1.ΔAC_pos.le))) hv
  exact mem_finalized_of_payload ⟨hc.exec, hc.digests⟩ hA h0 R hF hxA

/-- **The certified guarantees of the healthy situation**, for all ledgers and any quorum rule with `Quorate`. -/
theorem healthyRun_of (hc : Faithful r) (ht : 2 * ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) {healthy : Time → Prop} (hs : ∀ gst, healthy gst → Consensus.Dynamic.HealthyService (epbsAdvert ep) r.2 gst ∧ Quorate r) :
    let K := epbsAdvert ep
    (∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → ∀ X gst, healthy gst → LedOn (epbsLeaders ep) K r.2 cap X (readyFrom K r.2 gst) (healFrom K r.2 cap X gst) →
      (reads r.2).ReadySafe (delays r.2 K.params.catchUp) g (healFrom K r.2 cap X gst)) ∧
    ∀ N, HealthyRun (epbsLeaders ep) (epbsTxAdvert ep N) r.2 fun gst => healthy gst ∧ GoodSlotsOn r.2 N (readyFrom K r.2 gst) r.2.horizon := by
  intro K
  have safe : ∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → ∀ X gst, healthy gst → LedOn (epbsLeaders ep) K r.2 cap X (readyFrom K r.2 gst) (healFrom K r.2 cap X gst) →
      (reads r.2).ReadySafe (delays r.2 K.params.catchUp) g (healFrom K r.2 cap X gst) := fun cap g hcap hg X gst hh hled => by
    obtain ⟨h, hQ⟩ := hs gst hh
    cases cap with
    | final => exact absurd rfl hcap
    | available => cases hg; exact healed_safe hc hQ ⟨by omega, ht.2⟩ hcap (whole h) id hled
    | stable => cases hg; exact healed_safe hc hQ ⟨by omega, ht.2⟩ hcap (whole h) id hled
  refine ⟨safe, fun N => ⟨fun cap g hg X gst hh hled => ?_, fun cap g hcap hg X gst hh hled => safe cap g hcap hg X gst hh.1 hled⟩⟩
  obtain ⟨hh, good⟩ := hh
  obtain ⟨h, hQ⟩ := hs gst hh
  by_cases hcap : cap = .final
  · subst hcap
    cases hg
    exact final_live hc hQ ⟨by omega, ht.2⟩ h (led_timely ht.1 hled) good
  -- until the heal point is enough. After the end of the run nothing is claimed
  intro x t t' hx hle hz v hv
  have h0 : 0 ≤ delays r.2 ((epbsTxAdvert ep N).params.latency cap X) := mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
  have h3 : healFrom K r.2 cap X gst ≤ r.2.horizon := by
    have := le_max_right t (healFrom K r.2 cap X gst)
    have h1 : max t (healFrom K r.2 cap X gst) + r.1.ΔAC + delays r.2 ((epbsTxAdvert ep N).params.latency cap X) ≤ t' := hle
    exact le_trans (by linarith [r.1.ΔAC_pos]) hz
  have key := healthy_live hc hQ ⟨by omega, ht.2⟩ hcap (whole h) id (PatternRecurrence.mono hled le_rfl h3) good (ready_heal cap X gst) (le_add_of_nonneg_right (mul_nonneg (by norm_num) r.1.ΔAC_pos.le))
  cases cap with
  | final => exact absurd rfl hcap
  | available => cases hg; exact key x t t' hx hle hz v hv
  | stable => cases hg; exact key x t t' hx hle hz v hv

/-! ## For a fixed set -/

theorem engineFinalTimely : EngineFinalTimely r := fun _ _ _ _ hc h1 h6 h hled good => final_live hc (quorate hc h) ⟨h1, h6⟩ (healthy_service h) hled good

theorem engineFinalLive : EngineFinalLive r := fun X N gst hc h2 h6 h hled good => engineFinalTimely X N _ gst hc (by omega) h6 h (led_timely h2 hled) good

/-- **A clean run of today's ePBS engine has all certified guarantees of the healthy situation**, for all ledgers. -/
theorem engineHealthyCorrect : EngineHealthyCorrect r := fun hc h2 h6 => healthyRun_of hc ⟨h2, h6⟩ fun _ h => ⟨healthy_service h, quorate hc h⟩

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineFinalTimely' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineFinalTimely

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineFinalLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineFinalLive

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineHealthyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineHealthyCorrect
end
