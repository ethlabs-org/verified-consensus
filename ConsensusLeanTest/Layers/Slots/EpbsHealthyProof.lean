module
public import ConsensusLeanTest.Layers.Slots.EpbsHealthy
public import ConsensusLeanTest.Layers.Slots.EpbsRunRecovery
import ConsensusLeanTest.Layers.Check.DisplaySame
import ConsensusLeanTest.Layers.Check.EpbsOutput
import ConsensusLeanTest.Layers.Slots.EpbsAsksRead
import ConsensusLeanTest.Layers.Slots.EpbsReads
import ConsensusLeanTest.Layers.Slots.EpbsRunRecoveryProof
import ConsensusLeanTest.Layers.Slots.EpbsSituations
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The healthy guarantees of today's ePBS output: the proof

A healthy run is renewed in time (`renews`). Then `TodayEpbsQuick.outputRecovers` says that the
output has all that is confirmed and is live, at the moments that `AsksRead` gives (`healed`). It is
safe from the first new block on. A leader brings one by the heal point (`settles`). Nobody
confirmed it before its slot: no node has a block before its slot begins, and a root is older than
the slot in which it is counted. `EpbsReads` makes this `ReadySafe` and `TxLive`. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **A healthy run has recovered** from slot `a` on. -/
private structure Healed (r : (epbsSystem ep V).Run) [Ordered r] (a : Nat) : Prop where
  shown : (display r).Recovered ((quick r).either (outcome r (catchUp r) (lookAhead r) 0)) a
  live : (outcome r (catchUp r) (lookAhead r) 0).Live 1 a
  fine : ∀ s ≥ a, time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (catchUp r) (lookAhead r) 0 s
  /-- No block is confirmed before its slot. -/
  late : ∀ n ≥ a, time r (4 * n + 2) ≤ r.2.horizon → ∀ v j, ∀ X : Spot r, ((quick r).either (outcome r (catchUp r) (lookAhead r) 0)).confirms v j X → n < slot X.block → n < j

/-- **A healthy run has recovered in time.** -/
private theorem healed (hc : Clean r) {X : ℕ+} {gst : Time} {s₀ : Nat} (h : LedRun r X gst s₀) : ∃ _ : Ordered r, ∃ a, InTime r X gst s₀ a ∧ Healed r a := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨o, R, some', few, fine, H, a, ha, hren⟩ := renews hc h
  have off := fewOffend gst hc h.healthy
  have hh := ((engineHealthyGood (r := r)) gst hc h.healthy).1
  have hh' : 3 * (honest r)ᶜ.ncard < 2 * Nat.card V := by omega
  obtain ⟨M, head, A, s1, s2, s3, s4⟩ := asksRead r (catchUp r) (lookAhead r) 0 hc (by
    change 4 * r.1.ΔAC ≤ ((5 : Nat) : Time) * r.1.ΔAC
    push_cast
    linarith) (.inl le_rfl) hh'
  have h1 := (TodayEpbsQuick.outputRecovers V (Name r) onPayload ep.k ep.c Nat _ slot Slots.Name.root _ (mail r) (record r) justified (knows r) (honest r) (quick r) M head s₀ H a R some' few off hren A).1
  have h2 := (TodayEpbsQuick.recovers V (Name r) onPayload ep.k ep.c _ slot Slots.Name.root _ (mail r) (record r) justified (knows r) (honest r) (quick r) s₀ H a R some' few off hren).1
  have := TodayEpbsQuick.works R
  have S := TodayEpbsQuick.setting R some' few off hren
  refine ⟨o, a, ha, Display.Same.recovered ⟨s1, s2, s3, s4⟩ h1, h2.live, fun s hs => fine s (ha.1.trans hs), fun n hn hz v j X hconf hX => ?_⟩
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
/-- A healthy run with leaders until the heal point, in the words of `LedRun`. -/
theorem ledRun {X : ℕ+} {gst : Time} (ht : 3 * ep.fgSlots ≤ ep.timeout) (h : Healthy (epbsLeaders ep) (epbsAdvert ep) r.2 gst)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X (readyFrom (epbsAdvert ep) r.2 gst) (healFrom (epbsAdvert ep) r.2 .available X gst))
    (hr : healFrom (epbsAdvert ep) r.2 .available X gst ≤ r.2.horizon) : ∃ s₀, LedRun r X gst s₀ := by
  have h0 : 0 ≤ readyFrom (epbsAdvert ep) r.2 gst := by
    have h1 : readyFrom (epbsAdvert ep) r.2 gst = max gst 0 + 19 * r.1.ΔAC + 1 := rfl
    have := r.1.ΔAC_pos
    have := le_max_right gst 0
    rw [h1]
    linarith
  obtain ⟨s₀, h1, h2⟩ := first_slot (r := r) h0
  exact ⟨s₀, ht, h, hled, hr, h1, h2⟩

omit [Nonempty V] in
/-- The available and the stable capability ask for the same leaders and start at the same time. -/
private theorem same_cap {cap : Capability} {X : (epbsAdvert ep).Idx} (gst : Time) (hcap : cap ≠ .final) :
    (∀ a b, LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X a b → LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X a b) ∧ healFrom (epbsAdvert ep) r.2 cap X gst = healFrom (epbsAdvert ep) r.2 .available X gst := by
  cases cap with
  | final => exact absurd rfl hcap
  | _ => exact ⟨fun _ _ => id, rfl⟩

/-- Leaders bring all transactions in a healed run, as long as they come. -/
private theorem brings_healed [Ordered r] (hc : Clean r) {X : ℕ+} {gst z : Time} {s₀ a : Nat} (h : LedRun r X gst s₀) (hs : s₀ ≤ a) (H : Healed r a)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X (readyFrom (epbsAdvert ep) r.2 gst) z) (hz : z ≤ r.2.horizon) : Brings r (catchUp r) (lookAhead r) 0 X a z := by
  have h0 := h.ready.trans (time_mono (r := r) (Nat.mul_le_mul_left 4 hs))
  refine brings hc (by decide) h.healthy.1 ?_ hled h0 hz fun s hs hh => (H.fine s hs hh).2
  have h1 : max gst 0 + 19 * r.1.ΔAC + 1 ≤ _ := h0
  have := r.1.ΔAC_pos
  linarith [le_max_left gst 0]

private theorem Healed.settled [Ordered r] {a s : Nat} (H : Healed r a) (hs : a ≤ s) (hh : time r (4 * s + 2) ≤ r.2.horizon) : ((quick r).either (outcome r (catchUp r) (lookAhead r) 0)).Settled 1 a s :=
  ⟨fun i h1 h2 => (H.fine i h1 ((time_mono (by omega)).trans hh)).1, hs, .inr (by omega)⟩

/-- **By the heal point the output is safe**: a leader has brought a new block. -/
private theorem settles [Ordered r] (hc : Clean r) {X : ℕ+} {gst : Time} {s₀ a : Nat} (h : LedRun r X gst s₀) (ha : InTime r X gst s₀ a) (H : Healed r a) :
    ∃ p, a < p ∧ time r (4 * p + 3) ≤ healFrom (epbsAdvert ep) r.2 .available X gst ∧ (display r).Safe ((quick r).either (outcome r (catchUp r) (lookAhead r) 0)) 1 a p := by
  have hk := ep.two_le_k
  have hheal : time r (4 * (a + X) + 7) ≤ healFrom (epbsAdvert ep) r.2 .available X gst := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha.1
    have := ha.2.1
    rw [show 4 * (a + (X : Nat)) + 7 = 4 * s₀ + (4 * b + 4 * X + 7) by omega]
    exact by_heal h (by omega)
  have hz := hheal.trans h.reached
  obtain ⟨n, p, Q, h1, h2, h3, h4, -⟩ := brings_healed hc h ha.1 H h.led h.reached a le_rfl ((time_mono (by omega)).trans hheal)
  have hset : ∀ s, a ≤ s → s ≤ n + 1 → ((quick r).either (outcome r (catchUp r) (lookAhead r) 0)).Settled 1 a s := fun s h5 h6 => H.settled h5 ((time_mono (by omega)).trans hz)
  refine ⟨n + 2, by omega, (time_mono (by omega)).trans hheal, H.shown.safe (n + 1) Q.block ⟨hset _ (by omega) le_rfl, fun s hs hgood v hv => ?_, fun v j hj => ?_⟩⟩
  · exact .inl (H.live n p Q (hset n h1 (by omega)) h3 trivial s hs hgood v hv)
  · exact H.late n h1 ((time_mono (by omega)).trans hz) v j Q.block hj (by omega)

/-- **Users who are ready read a safe ledger** from the heal point on. -/
theorem engineHealedSafe : EngineHealedSafe r := by
  intro cap X gst hcap hc ht h hled
  obtain ⟨e1, e2⟩ := same_cap (r := r) (X := X) gst hcap
  rw [e2] at hled ⊢
  replace hled := e1 _ _ hled
  have safe : ∀ i, (reads r.2).InCuts (healFrom (epbsAdvert ep) r.2 .available X gst) i → (reads r.2).ReadySafe (delays r.2 (epbsAdvert ep).params.catchUp) .confirmed (healFrom (epbsAdvert ep) r.2 .available X gst) := by
    rintro i ⟨hi, hh⟩
    obtain ⟨s₀, L⟩ := ledRun ht h hled (hh.trans (cutTime_horizon hc.exec hi))
    obtain ⟨o, a, ha, H⟩ := healed hc L
    obtain ⟨p, h1, h2, F⟩ := settles hc L ha H
    exact readySafe hc F (fun v i hr hs => H.settled (h1.le.trans hs) (slot_reached hc hr ((Nat.zero_le a).trans_lt (h1.trans_le hs)))) (.inr h2)
  exact ⟨fun u v i j hi => (safe i hi).1 u v i j hi, fun v i j hi => (safe i hi).2 v i j hi⟩

/-- **Transactions reach every ready reader** from the heal point on. -/
theorem engineHealthyLive : EngineHealthyLive r := by
  intro cap X gst hcap hc ht h hled x t t' hx hle hz v hv
  obtain ⟨e1, e2⟩ := same_cap (r := r) (X := X) gst hcap
  replace hled := e1 _ _ hled
  rw [e2] at hle
  have h3 : healFrom (epbsAdvert ep) r.2 .available X gst ≤ r.2.horizon := by
    have := r.1.ΔAC_pos
    have := Int.mul_nonneg (Int.natCast_nonneg (4 * (X.1 : Nat) + 9)) r.1.ΔAC_pos.le
    change _ + r.1.ΔAC + ((4 * (X.1 : Nat) + 9 : Nat) : Time) * r.1.ΔAC ≤ t' at hle
    have := le_max_right t (healFrom (epbsAdvert ep) r.2 .available X gst)
    exact le_trans (by linarith) hz
  obtain ⟨s₀, L⟩ := ledRun ht h (PatternRecurrence.mono hled le_rfl h3) h3
  obtain ⟨o, a, ha, H⟩ := healed hc L
  exact txLive hc H.shown.live (brings_healed hc L ha.1 H hled le_rfl) (fun s hs hh => H.settled hs hh) ((time_mono (by omega)).trans ha.2.2) x t t' hx hle hz v hv

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineHealedSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineHealedSafe

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineHealthyLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineHealthyLive
end
