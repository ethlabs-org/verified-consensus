module
public import ConsensusLeanTest.Layers.Slots.TodayRunShownEarly
public import ConsensusLeanTest.Layers.Slots.TodayRunShownProof
import ConsensusLeanTest.Layers.Optimistic.NodesRecoveryProof
import ConsensusLeanTest.Layers.Slots.TodayRunAssumed
import ConsensusLeanTest.Layers.Slots.TodayRunFew
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryLiveProof
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryProof
import ConsensusLeanTest.Layers.Slots.TodayRunVote
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Recovery of today's engine with optimistic confirmation: the proof

As `TodayRunRecoveryProof` and `TodayRunShownProof`. The run is renewed in the slot in which a node
holds a lock on a new block, also if it wrote this lock early in the same slot. From there on
`nodesRecover` applies, to the run with only those others whose vote reaches somebody. That they are
few is known from the start of the healthy part on (`few_healthy`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Optimistic.Link

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-- **What a healthy run gives**: it is renewed in time, as a run with few others. -/
structure Refreshed (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W : Time) (s₀ H a : Nat) : Prop where
  clean : Clean S rho true
  valid : (text S rho hn).Valid
  follows : (trimmed S rho hn c W 0).Follows
  assumed : Optimistic.Assumed (trimmed S rho hn c W 0)
    (fun s => ↑((today S rho c W 0).committee s)) (finals S rho hn)
  honest : 3 * (trimmed S rho hn c W 0).honestᶜ.ncard < 2 * Nat.card V
  few : ∀ s ≥ s₀, 2 * ((trimmed S rho hn c W 0).others s).ncard <
    (↑((today S rho c W 0).committee s) : Set V).ncard
  offend : 3 * {v | (text S rho hn).record.Offends v}.ncard < Nat.card V
  renewed : Optimistic.NodesRenewed (trimmed S rho hn c W 0) s₀ H a
  start : s₀ ≤ a
  good : ∀ s ≥ s₀, time E (4 * s + 2) ≤ rho.horizon →
    (Optimistic.outcome (run S rho hn c W 0 true)).good s

theorem fresh {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst W : Time}
    {s₀ : Nat} (hc : Clean S rho true) (hW : 4 * E.ΔAC ≤ W) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, ∃ H a, InTime S rho A X gst s₀ a true ∧
      Refreshed S rho hn (delays rho (goldilocksAdvert A).params.catchUp) W s₀ H a := by
  have hΔ := E.ΔAC_pos
  obtain ⟨o, hV, hf, -, ha⟩ := engineRunsWith (S := S) (rho := rho) (hn := hn) (on := true)
    (delays rho (goldilocksAdvert A).params.catchUp) W 0 hc hW (.inl le_rfl)
  obtain ⟨H, a, hs, hin, hren⟩ := renews (hn := hn) hc hW h
  obtain ⟨h1, h2⟩ := fewOffend (on := true) A gst W hc h.healthy
  have good : ∀ s ≥ s₀, time E (4 * s + 2) ≤ rho.horizon → (Optimistic.outcome (run S rho hn
      (delays rho (goldilocksAdvert A).params.catchUp) W 0 true)).good s :=
    fun s hs hz => healthyGood A X gst W s₀ hc hW h s hs hz
  refine ⟨o, H, a, hin, hc, hV, trim_follows hf, trim_assumed (ha rfl), h2, fun s hs' => ?_, h1,
    trim_renewed hren fun s v hv i h3 h4 => good i h3 ?_, hs, good⟩
  · refine few_healthy (gst := gst) hc ?_ (fun s => ?_) ?_
    · have := h.healthy.2.2.2
      rw [watched_eq] at this
      exact this
    · rw [← committee_size (hn := hn) _ _ _ hc s]
      exact committee_pos
    · have h3 : max gst 0 + ((19 : Nat) : Time) * E.ΔAC + 1 ≤ time E (4 * s₀) := h.ready
      have h4 := time_le (E := E) (Nat.mul_le_mul_left 4 hs')
      push_cast at h3
      linarith
  · obtain ⟨-, -, hz⟩ := hv.1 (4 * s + 4) (by omega) le_rfl
    exact (time_le (E := E) (by omega)).trans hz

/-- **A healthy run of today's engine recovers in time**, in a slot that is not before `s₀`. -/
theorem recovers_early {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst W : Time}
    {s₀ : Nat} (hc : Clean S rho true) (hW : 4 * E.ΔAC ≤ W) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, let r := healthyRun S rho hn A W true
      ∃ a ≥ s₀, InTime S rho A X gst s₀ a true ∧ RecoveredFrom true r a ∧
        ∀ s ≥ a, time E (4 * s + 2) ≤ rho.horizon → (outcomeOf true r).good s := by
  obtain ⟨o, H, a, hin, F⟩ := fresh (hn := hn) hc hW h
  exact ⟨o, a, F.start, hin, trim_recovered (Optimistic.nodesRecover _ _ _ _ s₀ H a
    (params (E := E) S hn).two_le_k (params (E := E) S hn).two_le_c F.valid F.follows F.assumed
      F.honest F.few F.offend F.renewed), fun s hs hz => F.good s (F.start.trans hs) hz⟩

/-! ## What users see -/

namespace Refreshed

variable [Ordered S rho hn] {c W : Time} {s₀ H a : Nat} (F : Refreshed S rho hn c W s₀ H a)
include F

/-- What is known of the settled slots of the renewed run. -/
theorem sure : Optimistic.Link.Sure (trimmed S rho hn c W 0) 1 a (a + 1) s₀ :=
  (sure_renewed (params (E := E) S hn).two_le_k (params (E := E) S hn).two_le_c F.valid F.follows
    F.assumed F.honest F.few F.offend F.renewed).1

theorem settled {v : V} {τ : Time} {t j k i : Nat}
    (R : Asks S rho hn c W 0 v τ t j k i true) (n : Nat) (h1 : a ≤ n) (h2 : n ≤ j) :
    (Oc (trimmed S rho hn c W 0)).Settled 1 a n :=
  ⟨fun i hi hi' => trim_good (F.good i (F.start.trans hi) (((time_le (by
    have := R.reader.slot
    omega)).trans R.low).trans R.reached)), h1, .inr (by omega)⟩

/-- **From the count of slot `p` on outputs are safe**, if every node has then confirmed a block
that is newer than slot `a`: no record is older then. -/
theorem early {p : Nat} (hp : a < p) {Q : Name S rho hn}
    (hQ : a < (text S rho hn).slot Q)
    (h : ∀ n ≥ p, time E (4 * n + 6) ≤ rho.horizon → ∀ v ∈ (run S rho hn c W 0 true).upTo n 6,
      (Optimistic.outcome (trimmed S rho hn c W 0)).confirms v n Q) :
    Early S rho hn c W 0 1 a (a + 1) (p + 1) s₀ := by
  refine ⟨F.clean, F.valid, F.sure, ⟨by omega, by omega⟩, F.settled, fun {v τ t j k i} R hj => ?_⟩
  have hs := R.reader.slot
  have D := F.sure
  have sj := F.settled R j (by omega) le_rfl
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have sn := F.settled R n (by omega) (by omega)
  have hk := (R.tip_early F.clean _).1 le_rfl
  -- the last count gave the node the new block
  have hc := h n (by omega) (((time_le (by omega)).trans R.low).trans R.reached) v
    (R.reader.last (by omega))
  have hQk := (D.shows_all R.reader_early (R.leads_early F.clean F.valid) sj sn (.inr hc)).1
  refine D.source_of sj hs.2 hk.1 fun e i hi ho => ?_
  have hQm : Q ≤ memo (trimmed S rho hn c W 0) v t _ := e ▸ hQk
  -- who has it, has it from later than slot `a`
  have hin : Q ∈ ((trimmed S rho hn c W 0).state v (4 * i + 6)).known.chains := by
    refine ((TodayCalls.fine (r := trimmed S rho hn c W 0) v (4 * i + 6)).1.sane).below _ ?_ Q hQm
    rcases ho with ho | ⟨w, hw, ho⟩
    · exact D.confirms_in ho
    · rw [ho]
      exact D.written_in hw
  have : (trimmed S rho hn c W 0).state = (run S rho hn c W 0 true).state := trim_state
  rw [this] at hin
  have := slot_le_of_has F.clean F.valid hin
  exact F.settled R i (by omega) hi

/-- **What users can rely on** from slot `a` on. -/
theorem mended {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst : Time}
    (h : LedRun S rho A X gst s₀) : Mended S rho hn c W s₀ a true where
  clean := F.clean
  led {v τ t j k i} R n h1 h2 p Q hQ := by
    have hQ : (Oc (trimmed S rho hn c W 0)).onlyLeader n p Q := by
      have e : (trimmed S rho hn c W 0).paper = _ := trim_paper
      change (trimmed S rho hn c W 0).paper.OnlyLeader n p Q
      rw [e]
      exact hQ
    exact (R.tip_early F.clean _).2 (F.sure.shows_led (F.settled R n h1 (by omega)) hQ h2
      (F.settled R j (by omega) le_rfl) R.reader_early (R.leads_early F.clean F.valid))
  valid := F.valid
  start := F.start
  ready := healthy_ready h

end Refreshed

/-- **A healthy run is mended in time.** -/
theorem mended_early {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst W : Time}
    {s₀ : Nat} (hc : Clean S rho true) (hW : 4 * E.ΔAC ≤ W) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, ∃ a, InTime S rho A X gst s₀ a true ∧
      Mended S rho hn (delays rho (goldilocksAdvert A).params.catchUp) W s₀ a true :=
  let ⟨o, _, a, ha, F⟩ := fresh hc hW h
  ⟨o, a, ha, F.mended h⟩

/-- **By the heal point outputs are on one chain and only grow**, from the count of some slot `p`
on: a leader has brought a new block by then. -/
theorem settles_early {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst : Time}
    {s₀ : Nat} (hc : Clean S rho true) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, ∃ a p, InTime S rho A X gst s₀ a true ∧
      4 * p ≤ 4 * s₀ + 32 * S.k + 44 * (X.1 : Nat) + 24 * S.δt + 5 * A.signGap + slack true ∧
        time E (4 * p + 7) ≤ healFrom (goldilocksAdvert A) rho .available X gst ∧ a < p ∧
          Mended S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC) s₀ a
            true ∧
            Steady S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC) 0
              (p + 1) true := by
  obtain ⟨o, H, a, ha, F⟩ := fresh (hn := hn) hc (W := 4 * E.ΔAC) le_rfl h
  have M := F.mended h
  -- the slots up to `a + X` are over by the heal point
  have h0 : 4 * a ≤ _ + 52 := ha.1
  have hheal : time E (4 * (a + (X.1 : Nat)) + 7) ≤
      healFrom (goldilocksAdvert A) rho .available X gst :=
    (time_le (by omega)).trans (by_heal h le_rfl)
  obtain ⟨n, p, Q, h1, h2, h3, h4, -⟩ := brings_healed h M h.led h.reached a le_rfl
    ((time_le (by omega)).trans hheal)
  have h5 : (Oc (trimmed S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC)
      0)).onlyLeader n p Q := by
    have e : (trimmed S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC)
      0).paper = _ := trim_paper
    change (trimmed S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC)
      0).paper.OnlyLeader n p Q
    rw [e]
    exact h3
  refine ⟨o, a, n + 1, ha, show _ ≤ _ + 52 by omega, (time_le (by omega)).trans hheal, by omega, M,
    (F.early (by omega) (Q := Q.block) (by omega) fun m hm hz v hv => ?_).steady⟩
  have live := (Optimistic.nodesRecover _ _ _ _ s₀ H a (params (E := E) S hn).two_le_k
    (params (E := E) S hn).two_le_c F.valid F.follows F.assumed F.honest F.few F.offend
      F.renewed).live
  have good : ∀ i ≥ a, i ≤ m → (Optimistic.outcome (trimmed S rho hn
      (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC) 0)).good i :=
    fun i h6 h7 => trim_good (F.good i (F.start.trans h6) ((time_le (by omega)).trans hz))
  exact live n p Q ⟨fun i h6 h7 => good i h6 (by omega), h1, .inr (by omega)⟩ h5 trivial m
    (by omega) (fun i h6 h7 => good i (by omega) h7) v hv

end Consensus.Layers.Slots.TodayRun
end
