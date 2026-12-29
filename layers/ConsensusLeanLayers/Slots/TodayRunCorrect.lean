module
public import ConsensusLeanLayers.Slots.TodayRunSleepyEarly
import ConsensusLeanLayers.Slots.TodayRunReadSafe
import ConsensusLeanLayers.Slots.TodayRunRecoveryLiveProof
import ConsensusLeanLayers.Slots.TodayRunRecoveryProof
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
private theorem recovers {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx}
    {gst W : Time} {s₀ : Nat} (hc : Clean S rho on) (hW : 4 * E.ΔAC ≤ W)
    (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, let r := healthyRun S rho hn A W on
      ∃ a ≥ s₀, InTime S rho A X gst s₀ a on ∧ RecoveredFrom on r a ∧
        ∀ s ≥ a, time E (4 * s + 2) ≤ rho.horizon → (outcomeOf on r).good s := by
  cases on with
  | false => exact recovers_from hc.toFaithful (quorate hc h.healthy) hW (h.service hW)
  | true =>
    exact recovers_early hc.toFaithful (quorate hc h.healthy) hW (h.service hW)

/-- **A healthy run of today's engine recovers in time.** -/
theorem engineRecovers : EngineRecovers S rho hn on := fun _ _ _ _ _ hc hW h =>
  let ⟨o, a, _, h⟩ := recovers hc hW h
  ⟨o, a, h⟩

/-- **After recovery transactions get in within a bounded time.** -/
theorem engineLive : EngineLive S rho hn on := by
  intro A X gst W s₀ hc hW h hled
  obtain ⟨o, a, hs, ha, hrec, hgood⟩ := recovers (hn := hn) hc hW h
  exact ⟨o, a, ha, hrec, fun s h1 hz => live_from hc.toFaithful (h.service hW) hled hs hrec
    hgood h1 hz⟩

/-! ## What users see after it -/

/-- **What users see is safe by the heal point.** -/
theorem engineShownSafe : EngineShownSafe S rho hn on := by
  intro A X gst s₀ hc h
  obtain ⟨o, a, p, -, h1, h2, h3, H, F⟩ := settles (hn := hn) hc.toFaithful
    (quorate hc h.healthy) le_rfl (h.service le_rfl)
  exact ⟨o, p, h1, (time_le (by omega)).trans h2,
    H.shownSafe (healthy_ready (h.service le_rfl)) h3.le F⟩

/-- **Users see their transactions within a bounded time.** -/
theorem engineShownLive : EngineShownLive S rho hn on := by
  intro A X gst s₀ hc h hled
  obtain ⟨o, a, ha, H⟩ := mended (hn := hn) hc.toFaithful (quorate hc h.healthy)
    (W := 4 * E.ΔAC) le_rfl (h.service le_rfl)
  refine ⟨o, a, ha, fun s hs v τ h1 h2 h3 x hx => ?_⟩
  have hg := H.start
  obtain ⟨t, j, i, hj, e, R⟩ := H.asks (healthy_ready (h.service le_rfl))
    (m := s + (X.1 : Nat) + 1) (by omega) h1 h2 h3
  rw [e]
  exact H.toServed.shows_txs (brings_healed (h.service le_rfl) H hled le_rfl) hs R (by omega) hx

/-! ## Sleepy runs and outages -/

/-- **Users who are ready read blocks on one chain in a sleepy run**, and never go back, for any
quorum rule. -/
theorem sleepyBlocks (hc : Faithful S rho on) (hF : ∀ hn, NoneAlone S rho hn)
    (h : Sleepy (goldilocksSleepyAdvert S) rho) : (chainTrace rho).ReadySafe
      (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed 0 := by
  cases on with
  | false => exact sleepyBlocks_off hc hF h
  | true => exact sleepyBlocks_early hc hF h

/-- **Users who are ready read a safe ledger in a sleepy run**, for any quorum rule. -/
theorem sleepySafe (hc : Faithful S rho on) (hF : ∀ hn, NoneAlone S rho hn)
    (h : Sleepy (goldilocksSleepyAdvert S) rho) : (reads rho).ReadySafe
      (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed 0 :=
  readySafe_of_blocks (sleepyBlocks hc hF h)

/-- **Transactions get in in a sleepy run**, for any quorum rule. -/
theorem sleepyLive {cap : Capability} {X : ℕ+} (hcap : cap ≠ .final) (hc : Faithful S rho on)
    (hF : ∀ hn, NoneAlone S rho hn) (h : Sleepy (goldilocksSleepyAdvert S) rho)
    (hled : LedOn (shapeLeaders S) (goldilocksSleepyAdvert S) rho cap X 0 rho.horizon) :
    (reads rho).TxLive (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed 0
      (delays rho ((goldilocksSleepyAdvert S).params.latency cap X)) := by
  cases on with
  | false => exact sleepyLive_off hcap hc hF h hled
  | true => exact sleepyLive_early hcap hc hF h hled

/-- **What a ready user read before an outage stays**, for any quorum rule. -/
theorem persists {T b₀ b₁ : Time} (hc : Faithful S rho on) (hF : ∀ hn, NoneAlone S rho hn)
    (h : Outage (goldilocksSleepyAdvert S) rho T b₀ b₁) :
    (reads rho).ProtectedReadyFrom (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed
      .confirmed T (b₁ + delays rho (goldilocksSleepyAdvert S).params.recovery) := by
  cases on with
  | false => exact persists_off hc hF h
  | true => exact persists_early hc hF h

/-- **Users who are ready read a safe ledger in a sleepy run.** -/
theorem engineSleepySafe : EngineSleepySafe S rho on := fun hc h =>
  sleepySafe hc.toFaithful (fun _ => noneAlone_of_sleepy hc h) h

/-- **Transactions get in in a sleepy run.** -/
theorem engineSleepyLive : EngineSleepyLive S rho on := fun _ _ hcap hc h hled =>
  sleepyLive hcap hc.toFaithful (fun _ => noneAlone_of_sleepy hc h) h hled

/-- **What a ready user read before an outage stays.** -/
theorem enginePersists : EnginePersists S rho on := fun _ _ _ hc h =>
  persists hc.toFaithful (fun _ => noneAlone_of_outage hc h) h

/-! ## All together -/

omit [DecidableEq V] in
/-- Today the available and the stable output are one. -/
theorem one_output {cap : Capability} {g : schema.Id} (h : cap ≠ .final)
    (hg : schema.output cap = some g) : g = .confirmed := by
  cases cap with
  | final => exact absurd rfl h
  | _ => exact (Option.some.inj hg).symm

/-- **All sleepy and outage guarantees**, in any situations that give what they need. -/
theorem sleepyRun_of (hc : Faithful S rho on) {sleepy : Prop} {outage : Time → Time → Time → Prop}
    (h1 : sleepy → Sleepy (goldilocksSleepyAdvert S) rho ∧ ∀ hn, NoneAlone S rho hn)
    (h2 : ∀ T b₀ b₁, outage T b₀ b₁ →
      Outage (goldilocksSleepyAdvert S) rho T b₀ b₁ ∧ ∀ hn, NoneAlone S rho hn) :
    SleepyRun (shapeLeaders S) (goldilocksSleepyAdvert S) rho sleepy outage where
  sleepySafe cap g h hg hs := by
    rw [one_output h hg]
    exact Consensus.Layers.Slots.TodayRun.sleepySafe hc (h1 hs).2 (h1 hs).1
  sleepyLive cap g h hg i hs hled := by
    rw [one_output h hg]
    exact Consensus.Layers.Slots.TodayRun.sleepyLive h hc (h1 hs).2 (h1 hs).1 hled
  persists g hg T b₀ b₁ h := by
    rw [one_output (cap := .stable) nofun hg]
    exact Consensus.Layers.Slots.TodayRun.persists hc (h2 _ _ _ h).2 (h2 _ _ _ h).1

/-- **Every clean run of today's engine keeps the certified guarantees of the sleepy and the outage
situation**, at every setup. -/
theorem engineSleepyCorrect (hc : Clean S rho on) : EngineSleepyCorrect S rho :=
  sleepyRun_of hc.toFaithful (fun h => ⟨h, fun _ => noneAlone_of_sleepy hc h⟩)
    fun _ _ _ h => ⟨h, fun _ => noneAlone_of_outage hc h⟩

/-- **Every clean run of today's engine keeps the certified guarantees** of its available and stable
output, with either setting of optimistic confirmation. -/
theorem engineCorrect (A : HealthyAssumptions S) (hc : Clean S rho on) :
    EngineCorrect S rho A where
  sleepy := engineSleepyCorrect hc
  healthyLive cap g h hg i gst hh hled := by
    rw [one_output h hg]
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
