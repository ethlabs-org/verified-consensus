module
public import ConsensusLeanLayers.Slots.EpbsAgree
public import ConsensusLeanLayers.Slots.EpbsHealthy
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsRunRecovery
import ConsensusLeanLayers.Check.DisplaySame
public import ConsensusLeanLayers.Check.EpbsIncluded
public import ConsensusLeanLayers.Slots.EpbsAsks
import ConsensusLeanLayers.Slots.EpbsAsksRead
import ConsensusLeanLayers.Slots.EpbsBackedRuns
import ConsensusLeanLayers.Slots.EpbsHealthySlots
public import ConsensusLeanLayers.Slots.EpbsReads
import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsRunRecoveryProof
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CoefficientAdapters
import ConsensusLeanLayers.Slots.EpbsCatchUp

public section

/-! # The healthy guarantees of today's ePBS output: the proof

For any quorum rule, and at the end for a fixed set. A healthy run is renewed in time (`renews`).
Then `TodayEpbsQuick.outputRecovers` says that the output has all that is confirmed and
is live, at the moments of the engine (`healed`). It is safe from the first
new block on. A leader brings one by the heal point (`settles`). Nobody
confirmed it before its slot: no node has a block before its slot begins, and a root is older than
the slot in which it is counted. `EpbsReads` makes this `ReadySafe` and `TxLive`. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **A healthy run has recovered** from slot `a` on. -/
structure Healed (r : (epbsSystem ep V).Run) [Ordered r] (a : Nat) : Prop where
  shown : (display r).Recovered ((quick r).either (outcome r (catchUp r) (lookAhead r) 0)) a
  live : (outcome r (catchUp r) (lookAhead r) 0).Live 1 a
  fine : ∀ s ≥ a, time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (catchUp r) (lookAhead r) 0 s
  /-- No block is confirmed before its slot. -/
  late : ∀ n ≥ a, time r (4 * n + 2) ≤ r.2.horizon → ∀ v j, ∀ X : Spot r, ((quick r).either (outcome r (catchUp r) (lookAhead r) 0)).confirms v j X → n < slot X.block → n < j
  /-- What the votes of a slot give. -/
  more : TodayEpbsQuick.Included (parts r (catchUp r) (lookAhead r) 0).size (committee r (catchUp r) (lookAhead r) 0) (heardRun r (catchUp r) (lookAhead r) 0) (quick r) (outcome r (catchUp r) (lookAhead r) 0) (moments r) (display r) a
  /-- A payload that is out gets in. -/
  takes : Takes r (catchUp r) (lookAhead r) 0 1 a
  /-- And a good slot has one. -/
  fill : ∀ n ≥ a, time r (4 * (n + 1) + 6) ≤ r.2.horizon → GoodSlot r.2 (n + 1) → ∃ B, Filled r (catchUp r) (lookAhead r) 0 n B

/-- **A healthy run has recovered in time.** -/
theorem healed (hc : Faithful r) {till : Time} (hQ : Quorate r till) {X : ℕ+} {gst : Time} {s₀ : Nat} (h : ServiceRun r X gst s₀ till) : ∃ _ : Ordered r, ∃ a, InTime r X gst s₀ a ∧ Healed r a := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨o, R, some', few, fine, H, a, ha, hren⟩ := renews hc hQ h
  have off := decided_few hc hQ
  have ho := h.honest hc
  have R₀ := allRuns hc ho hQ.faulty (catchUp r) look_ahead (.inl le_rfl)
  have A := engine_asks (L := (decided r).leaving) (F := (decided r).finalizing) hc ho look_ahead (.inl le_rfl) R₀
  have h1 := (TodayEpbsQuick.outputRecovers V (Name r) onPayload ep.k ep.c Nat _ slot Slots.Name.root _ (mail r) (decided r) justified (knows r) Set.univ (quick r) (moments r) (headThen r) s₀ H a R some' few off hren A).1
  have h2 := (TodayEpbsQuick.recovers V (Name r) onPayload ep.k ep.c _ slot Slots.Name.root _ (mail r) (decided r) justified (knows r) Set.univ (quick r) s₀ H a R some' few off hren).1
  have h3 := TodayEpbsQuick.included R some' few off hren A
  have h4 := TodayEpbsQuick.taken_renewed R some' few off hren A
  have := TodayEpbsQuick.works R
  have S := TodayEpbsQuick.setting_renewed R some' few off hren
  have same : Display.Same ((moments r).display (quick r) (heardRun r (catchUp r) (lookAhead r) 0) (parts r (catchUp r) (lookAhead r) 0) (headThen r)) (display r) :=
    ⟨fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ _ h C => asked_shows R₀ hc h C⟩
  refine ⟨o, a, ha, same.recovered h1, h2.live, fun s hs => fine s (ha.1.trans hs), fun n hn hz v j X hconf hX => ?_,
    ⟨h3.led, fun n C h1 h2 v m h4 h5 h6 => (asked_shows R₀ hc h5 C).1 (h3.voted n C h1 h2 v m h4 h5 h6), h3.early, fun v m w C h4 h5 h6 h7 h8 => (asked_shows R₀ hc h6 C).1 (h3.shows v m w C h4 h5 h6 h7 h8)⟩,
    ⟨h4.next, fun n C k1 k2 v m k3 k4 k5 => (asked_shows R₀ hc k4 C).1 (h4.voted n C k1 k2 v m k3 k4 k5), h4.agreed, h4.reported, h4.ahead⟩,
    fun n hn hz good => filled hc ho look_ahead (prompt_of_psync h.service.sync) ?_ hz (fine n (ha.1.trans hn) ((time_mono (by omega)).trans hz)).2 good⟩
  swap
  · have h1 : max gst 0 + catchUp r + 1 ≤ time r (4 * s₀) := h.ready
    have h5 := time_mono (r := r) (show 4 * s₀ ≤ 4 * (n + 1) + 1 by have := ha.1; omega)
    linarith [catchUp_ge (r := r), le_max_left gst 0]
  obtain ⟨m, N, hN⟩ := TodayEpbsQuick.renewal hren
  have T := S.round hN hn fun i h1 h2 => (fine i h1 ((time_mono (by omega)).trans hz)).1
  have before : ∀ {u t}, X ∈ (heardRun r (catchUp r) (lookAhead r) 0).has u t → 4 * slot X.block < t := fun {u t} hu =>
    (R.chain.placed.start u t X hu).resolve_left fun e => by rw [e, R.chain.placed.genesis] at hX; omega
  -- who confirms a block has it 2 delays after the start of the slot, or it is part of a root
  rcases hconf with ⟨⟨Z, hZ | ⟨-, hv, hZ⟩, hle⟩, -⟩ | ⟨w, hw, hle⟩
  · have := before (S.found_in hZ hle)
    omega
  · obtain rfl : (knows r v (4 * j + 6)).root = Z := Option.some.inj hZ
    have hin : (knows r v (4 * j + 6)).root ∈ (heardRun r (catchUp r) (lookAhead r) 0).has v (4 * j + 6) := by
      rcases S.runs.tied.root v (4 * j + 6) with e | ⟨b, hb, h, e⟩
      · rw [e]; exact S.runs.tied.genesis v _
      · exact S.given.knows.below v _ b hb _ (S.runs.finality.finalize b h _ e).2.2.1
    have := before (S.given.knows.below v _ _ hin X hle)
    by_contra hj
    obtain rfl : j = n := by omega
    -- all that is a root by the count of a good slot was there 2 delays after its start
    have := before (S.given.knows.below v _ _ (T.there (T.root v (4 * j + 6) (by omega)) (S.given.chain.before j 2 6 (by omega) hv) (S.given.chain.climbs v _ _ (by omega))) X hle)
    omega
  · obtain ⟨u, hu⟩ := S.quick_has ⟨v, w, hw, hle⟩
    have := before hu
    omega

omit [Nonempty V] in
/-- A healthy run with leaders until the heal point, in the words of `ServiceRun`. -/
theorem serviceRun {X : ℕ+} {gst till : Time} (ht : ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) (h : Service (epbsAdvert ep) r.2 (lookAhead r) gst till)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X (readyFrom (epbsAdvert ep) r.2 gst) (healFrom (epbsAdvert ep) r.2 .available X gst))
    (hr : healFrom (epbsAdvert ep) r.2 .available X gst ≤ till) : ∃ s₀, ServiceRun r X gst s₀ till := by
  have h0 : 0 ≤ readyFrom (epbsAdvert ep) r.2 gst := by
    have := r.1.ΔAC_pos
    have := le_max_right gst 0
    rw [ready_eq]
    linarith [catchUp_ge (r := r)]
  obtain ⟨s₀, h1, h2⟩ := first_slot (r := r) h0
  exact ⟨s₀, ht, h, hled, hr, h1, h2⟩

omit [Nonempty V] in
/-- The available and the stable capability ask for the same leaders and start at the same time. -/
private theorem same_cap {cap : Capability} {X : (epbsAdvert ep).Idx} (gst : Time) (hcap : cap ≠ .final) :
    (∀ a b, LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X a b → LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X a b) ∧ healFrom (epbsAdvert ep) r.2 cap X gst = healFrom (epbsAdvert ep) r.2 .available X gst := by
  cases cap with
  | final => exact absurd rfl hcap
  | _ => exact ⟨fun _ _ => id, rfl⟩

/-- Leaders bring new blocks in a healed run, as long as they come. -/
private theorem brings_healed [Ordered r] (hc : Faithful r) {X : ℕ+} {gst till z : Time} {s₀ a : Nat} (h : ServiceRun r X gst s₀ till) (hs : s₀ ≤ a) (H : Healed r a)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X (readyFrom (epbsAdvert ep) r.2 gst) z) (hz : z ≤ r.2.horizon) : Brings r (catchUp r) (lookAhead r) 0 X a z := by
  have h0 := h.ready.trans (time_mono (r := r) (Nat.mul_le_mul_left 4 hs))
  exact brings hc (by decide) hled h0 hz fun s hs hh => (H.fine s hs hh).2

theorem Healed.settled [Ordered r] {a s : Nat} (H : Healed r a) (hs : a ≤ s) (hh : time r (4 * s + 2) ≤ r.2.horizon) : ((quick r).either (outcome r (catchUp r) (lookAhead r) 0)).Settled 1 a s :=
  ⟨fun i h1 h2 => (H.fine i h1 ((time_mono (by omega)).trans hh)).1, hs, .inr (by omega)⟩

/-- **By the heal point the output is safe**: a leader has brought a new block. -/
private theorem settles [Ordered r] (hc : Faithful r) {X : ℕ+} {gst till : Time} {s₀ a : Nat} (h : ServiceRun r X gst s₀ till) (ha : InTime r X gst s₀ a) (H : Healed r a) :
    ∃ p, a < p ∧ time r (4 * p + 3) ≤ healFrom (epbsAdvert ep) r.2 .available X gst ∧ (display r).Safe ((quick r).either (outcome r (catchUp r) (lookAhead r) 0)) 1 a p := by
  have hk := ep.two_le_k
  have hheal : time r (4 * (a + X) + 7) ≤ healFrom (epbsAdvert ep) r.2 .available X gst := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha.1
    have := ha.2.1
    rw [Today.resetSlots_eq] at this
    rw [show 4 * (a + (X : Nat)) + 7 = 4 * s₀ + (4 * b + 4 * X + 7) by omega]
    exact by_heal h (by omega)
  have hz := (hheal.trans h.reached).trans h.service.within
  obtain ⟨n, p, Q, h1, h2, h3, h4⟩ := (brings_healed hc h ha.1 H h.led (h.reached.trans h.service.within)).next le_rfl ((time_mono (by omega)).trans hheal)
  have hset : ∀ s, a ≤ s → s ≤ n + 1 → ((quick r).either (outcome r (catchUp r) (lookAhead r) 0)).Settled 1 a s := fun s h5 h6 => H.settled h5 ((time_mono (by omega)).trans hz)
  refine ⟨n + 2, by omega, (time_mono (by omega)).trans hheal, H.shown.safe (n + 1) Q.block ⟨hset _ (by omega) le_rfl, fun s hs hgood v hv => ?_, fun v j hj => ?_⟩⟩
  · exact .inl (H.live n p Q (hset n h1 (by omega)) h3 trivial s hs hgood v hv)
  · exact H.late n h1 ((time_mono (by omega)).trans hz) v j Q.block hj (by omega)

/-- **Users who are ready agree on blocks and on payloads** from the heal point on. -/
theorem healed_agree (hc : Faithful r) {till : Time} (hQ : Quorate r till) (ht : ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) {cap : Capability} (hcap : cap ≠ .final) {X : (epbsAdvert ep).Idx} {gst : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) gst till)
    (hr : healFrom (epbsAdvert ep) r.2 cap X gst ≤ r.2.horizon → healFrom (epbsAdvert ep) r.2 cap X gst ≤ till)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X (readyFrom (epbsAdvert ep) r.2 gst) (healFrom (epbsAdvert ep) r.2 cap X gst)) :
    ReadsAgree r (healFrom (epbsAdvert ep) r.2 cap X gst) := by
  obtain ⟨e1, e2⟩ := same_cap (r := r) (X := X) gst hcap
  rw [e2] at hled hr ⊢
  replace hled := e1 _ _ hled
  have safe : ∀ i ≤ r.2.events.length, healFrom (epbsAdvert ep) r.2 .available X gst ≤ r.2.cutTime i → ReadsAgree r (healFrom (epbsAdvert ep) r.2 .available X gst) := by
    intro i hi hh
    obtain ⟨s₀, L⟩ := serviceRun ht h hled (hr (hh.trans (cutTime_horizon hc.exec hi)))
    obtain ⟨o, a, ha, H⟩ := healed hc hQ L
    obtain ⟨p, h1, h2, F⟩ := settles hc L ha H
    exact readsAgree hc F (fun v i hr hs => H.settled (h1.le.trans hs) (slot_reached hc hr ((Nat.zero_le a).trans_lt (h1.trans_le hs)))) (.inr h2)
  exact ⟨fun u v i j hi hj hu => (safe i hu.1 hi).compatible u v i j hi hj hu, fun v i j hij hi hu => (safe i hu.1 hi).grows v i j hij hi hu⟩

/-- **So they read a safe ledger.** -/
theorem healed_safe (hc : Faithful r) {till : Time} (hQ : Quorate r till) (ht : ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) {cap : Capability} (hcap : cap ≠ .final) {X : (epbsAdvert ep).Idx} {gst : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) gst till)
    (hr : healFrom (epbsAdvert ep) r.2 cap X gst ≤ r.2.horizon → healFrom (epbsAdvert ep) r.2 cap X gst ≤ till)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X (readyFrom (epbsAdvert ep) r.2 gst) (healFrom (epbsAdvert ep) r.2 cap X gst)) :
    (reads r.2).ReadySafe (delays r.2 (epbsAdvert ep).params.catchUp) .confirmed (healFrom (epbsAdvert ep) r.2 cap X gst) := (healed_agree hc hQ ht hcap h hr hled).readySafe hc

/-- **Transactions reach every ready reader** from the heal point on, if good slots recur. -/
theorem healthy_live (hc : Faithful r) {till : Time} (hQ : Quorate r till) (ht : ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) {cap : Capability} (hcap : cap ≠ .final) {X : (epbsAdvert ep).Idx} {gst : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) gst till)
    (hr : healFrom (epbsAdvert ep) r.2 cap X gst ≤ r.2.horizon → healFrom (epbsAdvert ep) r.2 cap X gst ≤ till)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X (readyFrom (epbsAdvert ep) r.2 gst) (healFrom (epbsAdvert ep) r.2 cap X gst))
    {N : ℕ+} {start b : Time} (good : GoodSlotsOn r.2 N start b) (hs : start ≤ healFrom (epbsAdvert ep) r.2 cap X gst) (hb : r.2.horizon ≤ b + 5 * r.1.ΔAC) :
    (reads r.2).TxLive (delays r.2 (epbsAdvert ep).params.catchUp) .confirmed (healFrom (epbsAdvert ep) r.2 cap X gst) (delays r.2 (4 * N + 12)) := by
  intro x t t' hx hle hz v hv
  obtain ⟨e1, e2⟩ := same_cap (r := r) (X := X) gst hcap
  rw [e2] at hle hr hled hs
  replace hled := e1 _ _ hled
  have h3 : healFrom (epbsAdvert ep) r.2 .available X gst ≤ r.2.horizon := by
    have := r.1.ΔAC_pos
    have := Int.mul_nonneg (Int.natCast_nonneg (4 * (N : Nat) + 12)) r.1.ΔAC_pos.le
    change _ + r.1.ΔAC + ((4 * (N : Nat) + 12 : Nat) : Time) * r.1.ΔAC ≤ t' at hle
    have := le_max_right t (healFrom (epbsAdvert ep) r.2 .available X gst)
    exact le_trans (by linarith) hz
  obtain ⟨s₀, L⟩ := serviceRun ht h hled (hr h3)
  obtain ⟨o, a, ha, H⟩ := healed hc hQ L
  exact txLive hc H.takes good H.fill (fun s hs hh => H.settled hs hh) ((time_mono (by omega)).trans ha.2.2) hs hb x t t' hx hle hz v hv

omit [Nonempty V] in
/-- The run has caught up before the heal point. -/
theorem ready_heal (cap : Capability) (X : ℕ+) (gst : Time) : readyFrom (epbsAdvert ep) r.2 gst ≤ healFrom (epbsAdvert ep) r.2 cap X gst :=
  ProtocolBlocks.ready_le_heal r.1.ΔAC_pos (catchUp_lt_healCoeff ep X cap)

/-! ## For a fixed set -/

theorem engineHealedSafe : EngineHealedSafe r := fun _ _ _ hcap hc ht h hled => healed_safe hc (quorate hc h) ht hcap (whole (healthy_service h)) id hled

theorem engineHealthyLive : EngineHealthyLive r := fun cap X _ gst hcap hc ht h hled good => by
  have := healthy_live hc (quorate hc h) ht hcap (whole (healthy_service h)) id hled good (ready_heal cap X gst) (le_add_of_nonneg_right (mul_nonneg (by norm_num) r.1.ΔAC_pos.le))
  cases cap with
  | final => exact absurd rfl hcap
  | _ => exact this

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineHealedSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineHealedSafe

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineHealthyLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineHealthyLive
end
