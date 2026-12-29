module
public import ConsensusLeanLayers.Slots.TodayRunQuorum
public import ConsensusLeanLayers.Slots.TodayRunHealthySlots
import ConsensusLeanLayers.Check.ResetOff
import ConsensusLeanLayers.Check.ResetQuick
import ConsensusLeanLayers.Check.TodayCallsRun
import ConsensusLeanLayers.Check.TodayCallsStep
import ConsensusLeanLayers.Combined.TodayCallsRecoveryProof
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunCalls
import ConsensusLeanLayers.Slots.TodayRunCatchUp
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunRenews
import ConsensusLeanLayers.Slots.TodayRunSettling
public import ConsensusLeanLayers.Slots.TodayRunSteps
import ConsensusLeanLayers.Slots.TodayVoting
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A healthy run of today's engine recovers: the proof

* **The slots are good** (`healthyGood` in `TodayRunHealthySlots`).
* **Few offend** (`fewOffend`). What offends in the text is slashable today, and two votes that an
  honest validator signed never are.
* **The run of nodes is renewed** (`renews`). This is the claim of `Combined/TodayReset`, or with
  early confirmation that of `Optimistic/Reset`, and `TodayRunRenews` has their premises. They speak
  of the run on paper, and a lock that a node holds on paper is one that it holds (`node_holds_off`,
  `node_holds_on`).

`TodayCalls.recovers` does the rest (`engineRecovers`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## A lock of the engine's node is one of the node here -/

section Lock

variable [Ordered S rho hn] {c W η : Time} {v : V} {t i : Nat} {l : AC.Lock}

/-- If the two nodes agree, a lock that matters has one here on the same block or above. -/
theorem lock_of {n : NodeState (goldilocksNode (params (E := E) S hn))} {T : Nat}
    {m : TodayCalls.State (protocol S rho hn c W η on)} (h : Agree c W η n T m)
    (hl : l ∈ n.ac.locks) (he : (T - 1) / 4 ≤ l.expiry) (hne : (⟨l.block⟩ : Name S rho hn) ≠ ⊥)
    (hF : (⟨n.fg.F.root⟩ : Name S rho hn) ≤ ⟨l.block⟩) :
    ∃ j L, (j, L) ∈ Node.LockState.locks m.locks ∧ L.last = l.expiry ∧
      (⟨l.block⟩ : Name S rho hn) ≤ L.block := by
  have hr : m.known.root ≤ ⟨l.block⟩ := h.known.root ▸ hF
  obtain ⟨b, j, f, x⟩ := l
  cases f with
  | true =>
    exact ⟨j, ⟨"fast", ⟨b⟩, x⟩, (h.locks.fast j ⟨"fast", ⟨b⟩, x⟩ hr he rfl).2 hl, rfl, le_rfl⟩
  | false =>
    obtain ⟨L, h1, -, h2, h3⟩ := (h.locks.slow j x ⟨b⟩ hne hr he).2 ⟨⟨b⟩, le_rfl, hl⟩
    exact ⟨j, L, h1, h2, h3⟩

omit [Ordered S rho hn] in
/-- The calls before a cut come first. -/
theorem upToCut_prefix {T a b : Nat} (hab : a ≤ b) :
    ∃ l, upToCut S rho hn v T b = upToCut S rho hn v T a ++ l := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨[], (List.append_nil _).symm⟩
  | succ b _ ih =>
    obtain ⟨l, hl⟩ := ih
    by_cases h : InStep S rho hn v T b
    · exact ⟨l ++ took S rho hn b, by rw [upToCut_in h, hl, List.append_assoc]⟩
    · exact ⟨l, by rw [upToCut_out h, hl]⟩

/-- The calls of a step before a cut are the first calls of the step. -/
theorem step_prefix (hc : Faithful S rho on) :
    ∃ l, (run S rho hn c W η on).step v t = upToCut S rho hn v (t + 1) i ++ l := by
  obtain ⟨l, hl⟩ := upToCut_prefix (S := S) (rho := rho) (hn := hn) (v := v) (T := t + 1)
    (le_max_left i (cutMap S rho hn rho.events.length))
  have hstep := step_eq (c := c) (W := W) (η := η) (T := t) (v := v) hc
    (b := max i (cutMap S rho hn rho.events.length)) fun j h1 ⟨l, hl⟩ =>
      absurd (lt_cuts S rho hn (by rw [hl.2]; exact nofun))
        (not_lt.2 ((le_max_right _ _).trans h1))
  exact ⟨l, hstep.trans hl⟩

/-- The state here at a cut within a step is one between two calls. -/
theorem fold_within (hc : Faithful S rho on) :
    (upToCut S rho hn v (t + 1) i).foldl (TodayCalls.State.take (t + 1))
        ((run S rho hn c W η on).state v t) =
      (run S rho hn c W η on).within v t (upToCut S rho hn v (t + 1) i).length := by
  obtain ⟨l, hl⟩ := step_prefix (c := c) (W := W) (η := η) (v := v) (t := t) (i := i) hc
  unfold TodayCalls.Run.within
  rw [hl, List.take_left]

end Lock

/-! ## The renewal -/

omit [Fintype V] [DecidableEq V] in
/-- When the votes of a slot have arrived, a node has on paper what it has. -/
private theorem old_paper {B : Type} [PartialOrder B] [OrderBot B] {P : TodayCalls.Parts V B}
    {r : TodayCalls.Run P} {v : V} {s : Nat} {b : B}
    (hb : b ∈ (r.state v (4 * s + 2)).known.chains) : b ∈ r.paper.has v (4 * s + 2) := by
  change b ∈ (r.at v (4 * s + 2)).known.chains
  rwa [TodayCalls.at_id (by omega)]

/-- **The run is renewed in time**, not before slot `s₀`, for any quorum rule. This is the claim of
`Combined/TodayReset`, and with early confirmation that of `Optimistic/Reset`. A healthy run meets
their premises. -/
theorem renews [Ordered S rho hn] {A : HealthyAssumptions S}
    {X : (healthyAdvert A).Idx} {gst W till : Time} {s₀ : Nat} (hc : Faithful S rho on)
    (hQ : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W) (h : ServiceRun S rho A X gst s₀ W till) :
    ∃ H a, s₀ ≤ a ∧ InTime S rho A X gst s₀ a on ∧
      RenewedIn on (healthyRun S rho hn A W on) s₀ H a := by
  have hr := room h le_rfl
  have hk := (params (E := E) S hn).two_le_k
  have hc2 := (params (E := E) S hn).two_le_c
  obtain ⟨p1, p2⟩ := pays (S := S) (A := A) (by
    have : A.finalSlots < S.δt := A.finalSlots_lt_δt
    omega)
  have hf := engineFollows (hn := hn) hc (c := delays rho (healthyAdvert A).params.catchUp) hW
    (.inl le_rfl)
  have hle : s₀ ≤ s₀ + Today.resetSlots S.k (X.1 : Nat) S.δt := Nat.le_add_right _ _
  have intime : ∀ {a}, a ≤ s₀ + Today.resetSlots S.k (X.1 : Nat) S.δt →
      InTime S rho A X gst s₀ a on := fun {a} hle => by
    refine ⟨?_, (time_le (by omega)).trans hr⟩
    rw [Today.resetSlots_eq] at hle
    cases on
    · change 4 * a ≤ _ + 50
      omega
    · change 4 * a ≤ _ + 52
      omega
  have good : ∀ {a}, a ≤ s₀ + Today.resetSlots S.k (X.1 : Nat) S.δt → ∀ s, s₀ ≤ s → s ≤ a →
      (outcomeOf on (healthyRun S rho hn A W on)).good s := fun hle s h1 h2 =>
    serviceGood hc hW h h1
      ((((time_le (by omega)).trans hr).trans h.reached).trans h.service.within)
  cases on with
  | false =>
    obtain ⟨runs, some, others, direct, first, grow, fine, H, D⟩ := meets_off hle hc hQ hW h hr
    obtain ⟨a, ha, hle, R⟩ := Today.backedRenewsInTime _ _ _ _ _ _ _ _ _ _ s₀ H _ (X.1 : Nat)
      runs some others direct (sole hc hQ) first grow D fine le_rfl X.1.pos p1 p2 hk hc2
    obtain ⟨v, Y, hY, hYH⟩ := R.raised
    obtain ⟨L, hL, rfl⟩ := node_holds_off hf hY
    exact ⟨H, a, ha, intime hle, good hle,
      fun s _ u hu i h1 h2 h3 => .inl (stayed hc h s u hu i h1 h2
        ((time_le (by omega)).trans ((intime hle).2.trans h.reached))),
      fun u b hb => R.old u b (old_paper hb), v, 4 * a + 2, by omega, 0, L, hL, hYH⟩
  | true =>
    obtain ⟨runs, some, others, grow, fine, H, D⟩ := meets_on hle hc hQ hW h hr
    obtain ⟨a, ha, hle, R⟩ := Optimistic.backedRenewsInTime _ _ _ _ _ _ _ _ _ _ _ s₀ H _
      (X.1 : Nat) runs some others (sole hc hQ) grow D fine le_rfl X.1.pos p1 p2 hk hc2
    refine ⟨H, a, ha, intime hle, good hle,
      fun s _ u hu i h1 h2 h3 => .inl (stayed hc h s u hu i h1 h2
        ((time_le (by omega)).trans ((intime hle).2.trans h.reached))),
      fun u b hb => R.old u b (old_paper hb), ?_⟩
    obtain ⟨v, ⟨Y, hY, hYH⟩ | hx⟩ := R.raised
    · obtain ⟨L, hL, rfl⟩ := node_holds_on hf ((Nat.le_succ 1).trans hk) hY
      exact .inl ⟨v, 4 * a + 2, by omega, 0, L, hL, hYH⟩
    · exact .inr ⟨v, hx⟩

/-- **A healthy run of today's engine is renewed in time.** -/
theorem engineRenews : EngineRenews S rho hn on := fun _ _ _ _ _ hc hW h =>
  let ⟨H, a, _, h⟩ := renews hc.toFaithful (quorate hc h.healthy) hW (h.service hW)
  ⟨H, a, h⟩

/-- **A healthy run of today's engine recovers in time**, in a slot that is not before `s₀`. -/
theorem recovers_from {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst W till : Time}
    {s₀ : Nat} (hc : Faithful S rho) (hQ : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W)
    (h : ServiceRun S rho A X gst s₀ W till) :
    ∃ _ : Ordered S rho hn, let r := healthyRun S rho hn A W
      ∃ a ≥ s₀, InTime S rho A X gst s₀ a ∧ r.Recovered a ∧
        ∀ s ≥ a, time E (4 * s + 2) ≤ rho.horizon → r.outcome.good s := by
  have o := ordered (hn := hn) hc
  obtain ⟨H, a, hs, ha, hren⟩ := renews (hn := hn) hc hQ hW h
  exact ⟨o, a, hs, ha, TodayCalls.recovers_of (params (E := E) S hn).two_le_k
    (params (E := E) S hn).two_le_c (textValid hc) (engineFollows hc hW (.inl le_rfl))
      (backed hc hQ.faulty) members_in (binds hc hQ) hren,
        fun s hs' hz => serviceGood hc hW h (hs.trans hs') hz⟩

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.healthyGood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.healthyGood

/-- info: 'Consensus.Layers.Slots.TodayRun.fewOffend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.fewOffend

/-- info: 'Consensus.Layers.Slots.TodayRun.engineRenews' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineRenews
end
