module
public import ConsensusLeanTest.Layers.Slots.TodayRunHealthy
public import ConsensusLeanTest.Layers.Slots.TodayRunShownProof
import ConsensusLeanTest.Layers.Slots.TodayProof
import ConsensusLeanTest.Layers.Slots.TodayRunCalls
import ConsensusLeanTest.Layers.Slots.TodayRunLedger
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryLiveProof
import ConsensusLeanTest.Layers.Slots.TodayRunSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Events
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Reads
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Sleepy
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts

public section

/-! # The healthy guarantees of today's available output: the proof

`TodayRunShownProof` says what a node shows in a state between two events, and `TodayRunLedger` that
a ledger has what the shown block has. What is left is to find these states:

* `TxLive` reads at the end of a time. The clock of the node is then at that time.
* `ReadySafe` reads after any event, by the clock of the node, which may be late. It is only late
  within a step: after the tick of a step the clock is in the step, and before it the clock is in
  the step before (`Healed.asks_cut`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-! ## The run -/

omit [Fintype V] [DecidableEq V] in
/-- The first slot that starts at time `r` or later. -/
private theorem first_slot {r : Time} (h0 : 0 ≤ r) :
    ∃ s, r ≤ time E (4 * s) ∧ time E (4 * s) < r + 4 * E.ΔAC := by
  classical
  have hΔ := E.ΔAC_pos
  have hex : ∃ s, r ≤ time E (4 * s) := by
    refine ⟨r.toNat, ?_⟩
    unfold time
    push_cast
    rw [Int.toNat_of_nonneg h0]
    have := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 hΔ) h0
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero =>
    unfold time
    push_cast
    linarith
  | succ s =>
    have h1 := not_le.1 (Nat.find_min hex (m := s) (by omega))
    unfold time at h1 ⊢
    push_cast at h1 ⊢
    linarith

/-- A healthy run with leaders until the heal point, in the words of `LedRun`. -/
private theorem ledRun {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst : Time}
    (h : Healthy (shapeLeaders S) (goldilocksAdvert A) rho gst)
    (hled : LedOn (shapeLeaders S) (goldilocksAdvert A) rho .available X
      (readyFrom (goldilocksAdvert A) rho gst) (healFrom (goldilocksAdvert A) rho .available X gst))
    (hr : healFrom (goldilocksAdvert A) rho .available X gst ≤ rho.horizon) :
    ∃ s₀, LedRun S rho A X gst s₀ := by
  have h0 : 0 ≤ readyFrom (goldilocksAdvert A) rho gst := by
    have h1 : readyFrom (goldilocksAdvert A) rho gst =
      max gst 0 + ((19 : Nat) : Time) * E.ΔAC + 1 := rfl
    have := E.ΔAC_pos
    have := le_max_right gst 0
    rw [h1]
    push_cast
    linarith
  obtain ⟨s₀, h1, h2⟩ := first_slot (E := E) h0
  exact ⟨s₀, h, hled, hr, h1, h2⟩

omit [DecidableEq V] in
/-- The available and the stable capability ask for the same leaders and start at the same time. -/
private theorem same_cap {A : ContractAssumptions S} {cap : Capability}
    {X : (goldilocksAdvert A).Idx} (gst : Time) (hcap : cap ≠ .final) :
    (∀ a b, LedOn (shapeLeaders S) (goldilocksAdvert A) rho cap X a b →
      LedOn (shapeLeaders S) (goldilocksAdvert A) rho .available X a b) ∧
      healFrom (goldilocksAdvert A) rho cap X gst =
        healFrom (goldilocksAdvert A) rho .available X gst := by
  cases cap with
  | final => exact absurd rfl hcap
  | _ => exact ⟨fun _ _ => id, rfl⟩

/-! ## Transactions -/

/-- **Transactions reach every ready reader.** -/
theorem engineHealthyLive : EngineHealthyLive S rho := by
  intro A cap X gst hcap hc h hled x t t' hx ht hz v hv
  obtain ⟨e1, e2⟩ := same_cap (S := S) (rho := rho) (A := A) (X := X) gst hcap
  replace hled := e1 _ _ hled
  rw [e2] at ht
  have hΔ := E.ΔAC_pos
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  set heal := healFrom (goldilocksAdvert A) rho .available X gst
  change max t heal + E.ΔAC + ((4 * (X.1 : Nat) + 9 : Nat) : Time) * E.ΔAC ≤ t' at ht
  have hX : 0 ≤ ((X.1 : Nat) : Time) * E.ΔAC := Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le
  push_cast at ht
  have h1 := le_max_left t heal
  have h2 := le_max_right t heal
  have h3 : heal ≤ rho.horizon := le_trans (by linarith) hz
  obtain ⟨s₀, H⟩ := ledRun h (PatternRecurrence.mono hled le_rfl h3) h3
  have h4 : 0 ≤ heal :=
    Int.add_nonneg (le_max_right _ _) (Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le)
  obtain ⟨o, a, ha, hlive⟩ := engineShownLive (hn := hn) A X gst s₀ hc H hled
  obtain ⟨s, h5, h6⟩ := first_slot (E := E) (h4.trans h2)
  have has : a ≤ s := by
    have := time_lt ((ha.2.trans (h2.trans h5)).trans_lt (time_lt_succ _))
    omega
  have hs := hlive s has v t' ?_ hz hv.1 x ?_
  · have h0 : 0 ≤ t' := by linarith
    have hI : (Consensus.reads rho).endCut t' ≤ rho.events.length := Nat.findGreatest_le _
    refine mem_read (hn := hn) hc hI (fun hf => hv.1 (rho.point.faultyAt_mono
      (cutTime_endCut_le S rho h0) hf)) ?_
    have hnow := (Goldilocks.Obligations.Growing.ready_read_cut_at S rho hn
      ⟨hc.valid, hc.signed⟩ (Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le) h0 hz hv).2.2
    unfold shown at hs
    rw [today_stateAt] at hs
    rw [outputAt_eq]
    dsimp only
    rw [show (Simulation.stateAt S rho hn v ((Consensus.reads rho).endCut t')).now = t' from hnow]
    exact hs
  · have e : time E (4 * (s + (X.1 : Nat)) + 6) =
        time E (4 * s) + (4 * ((X.1 : Nat) : Time) * E.ΔAC + 6 * E.ΔAC) := by
      unfold time
      push_cast
      ring
    rw [e]
    linarith
  · obtain ⟨u, τ, b1, b2, b3⟩ := hx
    exact ⟨u, τ, b1, b2.trans (h1.trans h5), b3⟩

/-! ## Safety -/

/-- **The event of a tick**: the node's first call in it is at the cut of the event. -/
private theorem tick_event (hc : Clean S rho) {v : V} {T : Nat}
    (hu : rho.point.HonestAt v (time E T)) (ha : E.awake v (time E T) = true)
    (hz : time E T ≤ rho.horizon) :
    ∃ q ℓ, rho.events[q]? = some (.tick v (time E T)) ∧
      (simTraceAt S rho hn).CallAt (rho.ownKey v) (cutMap S rho hn q) (.ac ℓ) ∧ ℓ.call = .tick ∧
        (simTraceAt S rho hn).time (cutMap S rho hn q) = time E T ∧
          cutMap S rho hn q < cutMap S rho hn (q + 1) := by
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 (hc.valid.tick_total v _ (time_nonneg T) hz hu ha)
  obtain ⟨hg, he⟩ := simTraceAt_tick_public_group S rho hn hc.valid hq ⟨(T : Int), mul_comm _ _⟩
  obtain ⟨ℓ, h1, h2, h3⟩ := Compose.tick_first_cut _ _ _ hg
  have := List.length_pos_iff.2 hg.1
  exact ⟨q, ℓ, hq, h2, h1, h3, by omega⟩

namespace Healed

variable [Ordered S rho hn] {c W : Time} {g a : Nat}

/-- **A user can ask after any event**, by the clock of the node. -/
theorem asks_cut (H : Healed S rho hn c W g a) {v : V} {i p : Nat} {c' : Time} (hp : g ≤ p)
    (hc' : E.ΔAC ≤ c') (hi : i ≤ rho.events.length) (hτ : time E (4 * p + 7) ≤ rho.cutTime i)
    (hv : rho.point.Ready c' v (rho.cutTime i)) :
    ∃ t j i', p < j ∧ Asks S rho hn c W v (Simulation.stateAt S rho hn v i).now t j
      (cutMap S rho hn i) i' := by
  have hc := H.clean
  have hev : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := by
    cases i with
    | succ n => exact ⟨n, rfl⟩
    | zero =>
      exact absurd (((time_nonneg _).trans_lt (time_lt_succ (4 * p + 6))).trans_le hτ)
        (lt_irrefl (0 : Time))
  obtain ⟨e, he⟩ : ∃ e, rho.events[n]? = some e := ⟨_, List.getElem?_eq_getElem hi⟩
  have hσ : rho.cutTime (n + 1) = e.time := by simp only [Model.Run.cutTime, he]
  have hz := (hc.valid.in_horizon e (List.mem_of_getElem? he)).2
  rw [← hσ] at hz
  have h0 := (time_nonneg _).trans hτ
  obtain ⟨T, hT⟩ := exists_within (E := E) h0
  have hm2 := time_lt (hτ.trans_lt hT.2)
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have hlow : time E T ≤ rho.cutTime (n + 1) := time_step (E := E) T ▸ hT.1
  have hlt : rho.cutTime (n + 1) < time E T + E.ΔAC := by
    refine hT.2.trans_eq ?_
    unfold time
    push_cast
    ring
  have hu : rho.point.HonestAt v (time E T) := fun hf => hv.1 (rho.point.faultyAt_mono hlow hf)
  have ha : E.awake v (time E T) = true :=
    hv.2 _ (max_le (time_nonneg T) (by linarith)) hlow
  have calm : ∀ q, (simTraceAt S rho hn).RestartAt (rho.ownKey v) q →
      (simTraceAt S rho hn).time q ≠ time E T := fun q hq e => by
    have h1 := H.calm v q hq
    rw [e] at h1
    have := time_lt (h1.trans_lt (time_lt_succ _))
    omega
  obtain ⟨t, i', ht, hR⟩ := readAt (hn := hn) (k := cutMap S rho hn (n + 1)) hc c W 0 hlow hT.2 hv.1
    hz ha calm (fun j hj => time_le_of_lt_cutMap S rho hn hc.valid hi hj) (fun j hj _ => by
      have h1 := (Goldilocks.Obligations.readPoint_after_event S rho hn hev he).2
      rw [← simTraceAt_eq, ← hσ] at h1
      exact h1.trans (simTraceAt_time_mono S rho hn hc.valid hj))
    (Goldilocks.Obligations.Growing.cutMap_boundary S rho hn _ _) (by omega)
  have htT : t ≤ T := by omega
  have hle := time_le (E := E) htT
  obtain ⟨q, ℓ, hq, hℓ, hcall, hqt, hlen⟩ := tick_event (hn := hn) hc hu ha (hlow.trans hz)
  have hnow := Goldilocks.Obligations.now_mono S rho hn hev v
  have hclock := (Goldilocks.Obligations.now_bounds_cut S rho hn hev v hi).2
  -- the clock is not before the last tick
  have h1 : time E t ≤ (Simulation.stateAt S rho hn v (n + 1)).now := by
    have ha' : E.awake v (time E t) = true := by
      rcases ht with rfl | ⟨rfl, h⟩
      · exact ha
      refine hv.2 _ (max_le (time_nonneg t) ?_) (hle.trans hlow)
      have : time E (t + 1) = time E t + E.ΔAC := by
        unfold time
        push_cast
        ring
      linarith
    obtain ⟨q, ℓ, hq, hℓ, hcall, hqt, -⟩ := tick_event (hn := hn) hc
      (fun hf => hu (rho.point.faultyAt_mono hle hf)) ha' ((hle.trans hlow).trans hz)
    have h2 : q < n + 1 := by
      by_contra h
      exact absurd ((hR.ticks _ ℓ _ hℓ hcall hqt).2 le_rfl)
        (cutMap_mono S rho hn (not_lt.1 h)).not_gt
    exact (Goldilocks.Obligations.now_after_local_event S rho hn hev hq rfl).ge.trans (hnow h2)
  -- and it is not at the next one
  have h2 : (Simulation.stateAt S rho hn v (n + 1)).now < time E (t + 1) := by
    rcases ht with rfl | ⟨rfl, -⟩
    · exact hclock.trans_lt hT.2
    by_contra h4
    have h5 := Goldilocks.Obligations.tick_before_stored_clock S rho hn hev hq
      ((time_nonneg t).trans_lt (time_lt_succ t)) (not_lt.1 h4) fun q' _ hq' => by
        obtain ⟨hg, -⟩ := simTraceAt_restart S rho hn hc.valid hq'
        obtain ⟨l, hl, e⟩ := Goldilocks.Node.restart_cuts (rho.ownKey v)
          ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn q')) (time E (t + 1))
        obtain ⟨h6, h7⟩ := Compose.group_cut hg (k := 0) (c := .ac l) (by
          change (Goldilocks.Node.restart _ _ _).2[0]? = _
          rw [e]
          rfl)
        exact calm _ ⟨l, h6, hl⟩ h7
    have h6 := (hR.ticks _ ℓ _ hℓ hcall hqt).1
      (hlen.trans_le (cutMap_mono S rho hn (Nat.succ_le_of_lt h5)))
    omega
  exact ⟨t, (t - 2) / 4, i', by omega, h1, h2, by omega,
    fun hf => hv.1 (rho.point.faultyAt_mono hclock hf), hclock.trans hz, hR⟩

end Healed

/-- **What a node shows after event `i`**, by its own clock. -/
private theorem outputAt_tip (hc : Clean S rho) {v : V} {i : Nat} (hi : i ≤ rho.events.length) :
    (⟨(outputAt S rho hn v i).root⟩ : Name S rho hn) =
      tip S rho hn v (cutMap S rho hn i) (Simulation.stateAt S rho hn v i).now := by
  rw [outputAt_eq, tip_eq hc hi]

/-- **Users who are ready read a safe ledger.** -/
theorem engineHealedSafe : EngineHealedSafe S rho := by
  intro A cap X gst hcap hc h hled
  obtain ⟨e1, e2⟩ := same_cap (S := S) (rho := rho) (A := A) (X := X) gst hcap
  rw [e2] at hled ⊢
  replace hled := e1 _ _ hled
  have reached : ∀ i, (Consensus.reads rho).InCuts
      (healFrom (goldilocksAdvert A) rho .available X gst) i →
      healFrom (goldilocksAdvert A) rho .available X gst ≤ rho.horizon := by
    rintro i ⟨hi, hh⟩
    refine hh.trans ?_
    cases i with
    | zero => exact hc.valid.horizon_nonneg
    | succ n =>
      obtain ⟨e, he⟩ : ∃ e, rho.events[n]? = some e := ⟨_, List.getElem?_eq_getElem hi⟩
      have hσ : rho.cutTime (n + 1) = e.time := by simp only [Model.Run.cutTime, he]
      exact hσ.trans_le (hc.valid.in_horizon e (List.mem_of_getElem? he)).2
  have hcatch : E.ΔAC ≤ delays rho (goldilocksAdvert A).params.catchUp := by
    change E.ΔAC ≤ ((19 : Nat) : Time) * E.ΔAC
    have := E.ΔAC_pos
    push_cast
    linarith
  constructor
  · intro u v i j hi hj hu hv
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    obtain ⟨s₀, L⟩ := ledRun h hled (reached i hi)
    obtain ⟨o, a, p, -, h2, h3, H, Q, h4, h5⟩ := settles (hn := hn) hc L
    have hg := H.start
    obtain ⟨t, k, n, hk, R⟩ := H.asks_cut (p := p) (by omega) hcatch hi.1 (h2.trans hi.2) hu
    obtain ⟨t', k', n', hk', R'⟩ := H.asks_cut (p := p) (by omega) hcatch hj.1 (h2.trans hj.2) hv
    have h6 := H.compatible (by omega) (H.settled h3 h4 h5 R hk) R (by omega)
      (H.settled h3 h4 h5 R' hk') R'
    rw [← outputAt_tip hc hi.1, ← outputAt_tip hc hj.1] at h6
    exact h6.imp (read_mono hc hi.1 hj.1 hu.1 hv.1) (read_mono hc hj.1 hi.1 hv.1 hu.1)
  · intro v i j hi hij hj hu hv
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    obtain ⟨s₀, L⟩ := ledRun h hled (reached i hi)
    obtain ⟨o, a, p, -, h2, h3, H, Q, h4, h5⟩ := settles (hn := hn) hc L
    have hg := H.start
    obtain ⟨t, k, n, hk, R⟩ := H.asks_cut (p := p) (by omega) hcatch hi.1 (h2.trans hi.2) hu
    obtain ⟨t', k', n', hk', R'⟩ := H.asks_cut (p := p) (by omega) hcatch hj.1 (h2.trans hj.2) hv
    have h6 := H.grows R (by omega) (H.settled h3 h4 h5 R hk) (cutMap_mono S rho hn hij) R'
    rw [← outputAt_tip hc hi.1, ← outputAt_tip hc hj.1] at h6
    exact read_mono hc hi.1 hj.1 hu.1 hv.1 h6

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineHealthyLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineHealthyLive

/-- info: 'Consensus.Layers.Slots.TodayRun.engineHealedSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineHealedSafe
end
