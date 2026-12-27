module
public import ConsensusLeanTest.Layers.Slots.TodayRunSleepyEarly
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryLiveProof
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryProof
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What is claimed of today's engine holds, with optimistic confirmation or without

`engineCorrect` proves `EngineCorrect` for every clean run, with either setting of the switch. The
two settings are proved apart, since nodes confirm by different rules:

| | off | on |
| --- | --- | --- |
| recovery | `TodayRunRecoveryProof` | `TodayRunRecoveryEarly` |
| what one or two reads show | `TodayRunShownRead` | `TodayRunShownEarly` |
| sleepy runs and outages | `TodayRunSleepyProof` | `TodayRunSleepyEarly` |

What a user reads follows from the same facts about outputs in both (`Steady` and `Served`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## Recovery -/

/-- **A healthy run of today's engine recovers in time**, in a slot that is not before `s₀`. -/
private theorem recovers {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx}
    {gst W : Time} {s₀ : Nat} (hc : Clean S rho on) (hW : 4 * E.ΔAC ≤ W)
    (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, let r := healthyRun S rho hn A W on
      ∃ a ≥ s₀, InTime S rho A X gst s₀ a on ∧ RecoveredFrom on r a ∧
        ∀ s ≥ a, time E (4 * s + 2) ≤ rho.horizon → (outcomeOf on r).good s := by
  cases on with
  | false => exact recovers_from hc hW h
  | true => exact recovers_early hc hW h

/-- **A healthy run of today's engine recovers in time.** -/
theorem engineRecovers : EngineRecovers S rho hn on := fun _ _ _ _ _ hc hW h =>
  let ⟨o, a, _, h⟩ := recovers hc hW h
  ⟨o, a, h⟩

/-- **After recovery transactions get in within a bounded time.** -/
theorem engineLive : EngineLive S rho hn on := by
  intro A X gst W s₀ hc hW h hled
  obtain ⟨o, a, hs, ha, hrec, hgood⟩ := recovers (hn := hn) hc hW h
  exact ⟨o, a, ha, hrec, fun s h1 hz => live_from hc hW h hled hs hrec hgood h1 hz⟩

/-! ## What users see after it -/

/-- **What users see is safe by the heal point.** -/
theorem engineShownSafe : EngineShownSafe S rho hn on := by
  intro A X gst s₀ hc h
  obtain ⟨o, a, p, -, h1, h2, h3, H, F⟩ := settles (hn := hn) hc h
  exact ⟨o, p, h1, (time_le (by omega)).trans h2, H.shownSafe h3.le F⟩

/-- **Users see their transactions within a bounded time.** -/
theorem engineShownLive : EngineShownLive S rho hn on := by
  intro A X gst s₀ hc h hled
  obtain ⟨o, a, ha, H⟩ := mended (hn := hn) hc (W := 4 * E.ΔAC) le_rfl h
  refine ⟨o, a, ha, fun s hs v τ h1 h2 h3 x hx => ?_⟩
  have hg := H.start
  obtain ⟨t, j, i, hj, e, R⟩ := H.asks (m := s + (X.1 : Nat) + 1) (by omega) h1 h2 h3
  rw [e]
  exact H.toServed.shows_txs (brings_healed h H hled le_rfl) hs R (by omega) hx

/-! ## Sleepy runs and outages -/

/-- **Users who are ready read a safe ledger in a sleepy run.** -/
theorem engineSleepySafe : EngineSleepySafe S rho on := by
  cases on with
  | false => exact engineSleepySafe_off
  | true => exact engineSleepySafe_early

/-- **Transactions get in in a sleepy run.** -/
theorem engineSleepyLive : EngineSleepyLive S rho on := by
  cases on with
  | false => exact engineSleepyLive_off
  | true => exact engineSleepyLive_early

/-- **What a ready user read before an outage stays.** -/
theorem enginePersists : EnginePersists S rho on := by
  cases on with
  | false => exact enginePersists_off
  | true => exact enginePersists_early

/-! ## All together -/

omit [DecidableEq V] in
/-- Today the available and the stable output are one. -/
private theorem one_output {cap : Capability} {g : schema.Id} (h : cap ≠ .final)
    (hg : schema.output cap = some g) : g = .confirmed := by
  cases cap with
  | final => exact absurd rfl h
  | _ => exact (Option.some.inj hg).symm

omit [DecidableEq V] in
/-- Our latency for these outputs. -/
private theorem our_latency (A : ContractAssumptions S) {cap : Capability}
    (X : (goldilocksAdvert A).Idx) (h : cap ≠ .final) :
    (ourAdvert A).params.latency cap X = 4 * (X.1 : Nat) + 9 := by
  cases cap with
  | final => exact absurd rfl h
  | _ => rfl

/-- **Every clean run of today's engine keeps the certified guarantees of the sleepy and the outage
situation**, with our latency, at every setup. -/
theorem engineSleepyCorrect (hc : Clean S rho on) : EngineSleepyCorrect S rho where
  sleepySafe cap g h hg hs := by
    rw [one_output h hg]
    exact engineSleepySafe hc hs
  sleepyLive cap g h hg i hs hled := by
    rw [one_output h hg]
    exact engineSleepyLive cap i h hc hs hled
  persists g hg T b₀ b₁ h := by
    rw [one_output (cap := .stable) nofun hg]
    exact enginePersists T b₀ b₁ hc h

/-- **Every clean run of today's engine keeps the certified guarantees** of its available and stable
output, with our latency and with either setting of optimistic confirmation. -/
theorem engineCorrect (A : ContractAssumptions S) (hc : Clean S rho on) :
    EngineCorrect S rho A where
  sleepy := engineSleepyCorrect hc
  healthyLive cap g h hg i gst hh hled := by
    rw [one_output h hg, our_latency A i h]
    exact engineHealthyLive A cap i gst h hc hh hled
  healedSafe cap g h hg i gst hh hled := by
    rw [one_output h hg]
    exact engineHealedSafe A cap i gst h hc hh hled

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineSleepyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineSleepyCorrect

/-- info: 'Consensus.Layers.Slots.TodayRun.engineCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineCorrect

/-- info: 'Consensus.Layers.Slots.TodayRun.engineRecovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineRecovers

/-- info: 'Consensus.Layers.Slots.TodayRun.engineLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineLive

/-- info: 'Consensus.Layers.Slots.TodayRun.engineShownSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineShownSafe

/-- info: 'Consensus.Layers.Slots.TodayRun.engineShownLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineShownLive
end
