module
public import ConsensusLeanLayers.Slots.EpbsBackedRuns
public import ConsensusLeanLayers.Slots.EpbsHealthySlots
public import ConsensusLeanLayers.Slots.EpbsRunRecovery
import ConsensusLeanLayers.Check.EpbsRecovery
import ConsensusLeanLayers.Check.EpbsReset
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsRunRenews
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A healthy run of today's ePBS engine recovers: the proof

* **Few offend** (`fewOffend` in `EpbsHealthySlots`), and in the record of what is decided nobody
  does (`decided_few` in `EpbsBackedRuns`).
* **The run is renewed**, for any quorum rule (`renews`). `EpbsRunRenews` gives the premises of the
  claim that a healthy run is renewed in time, and `Combined/TodayEpbsReset` has the claim.

`TodayEpbsQuick.recovers` does the rest (`engineRecovers`). That the slots are good is
`engineHealthyGood`. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Model Blocks TodayEpbs Optimistic Chain

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-! ## The renewal -/

/-- **The run is renewed in time**, for any quorum rule. -/
theorem renews {X : ℕ+} {gst till : Time} {s₀ : Nat} (hc : Faithful r) (hQ : Quorate r till) (h : ServiceRun r X gst s₀ till) : ∃ _ : Ordered r,
    TodayEpbsQuick.Runs ep.k ep.c (committee r (catchUp r) (lookAhead r) 0) slot Slots.Name.root (heardRun r (catchUp r) (lookAhead r) 0) (mail r) (decided r) justified (knows r) Set.univ (quick r) ∧
    (∀ s, (committee r (catchUp r) (lookAhead r) 0 s).Nonempty) ∧ Today.FewOthers (committee r (catchUp r) (lookAhead r) 0) (heardRun r (catchUp r) (lookAhead r) 0) s₀ ∧
    (∀ s ≥ s₀, time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (catchUp r) (lookAhead r) 0 s) ∧
    ∃ H a, InTime r X gst s₀ a ∧ _root_.Consensus.Layers.Optimistic.Renewed (decided r) (parts r (catchUp r) (lookAhead r) 0) (quick r) (heardRun r (catchUp r) (lookAhead r) 0) s₀ H a (outcome r (catchUp r) (lookAhead r) 0) := by
  have := ordered hc
  have hr := room h le_rfl
  obtain ⟨runs, some, others, grow, good, H, D⟩ := meets hc hQ h hr
  obtain ⟨p1, p2⟩ := pays (ep := ep) h.timeout
  obtain ⟨a, ha, hle, R⟩ := TodayEpbsQuick.backedRenewsInTime _ _ _ _ _ _ _ _ _ _ _ _ _ _ s₀ H _ (X : Nat) runs some others (engineSole r _ hc hQ _) grow D good le_rfl X.pos p1 p2 ep.two_le_k ep.two_le_c
  have hle : a ≤ s₀ + Today.resetSlots ep.k (X : Nat) ep.timeout := hle
  refine ⟨‹_›, runs.toRuns, some, others, fun s hs => (service_good hc (h.honest hc) h.service).2 s (h.ready.trans (time_mono (by omega))), H, a, ⟨ha, ?_, (time_mono (by omega)).trans hr⟩, ⟨R.stayed, R.old⟩, R.good, R.raised⟩
  rw [Today.resetSlots_eq] at hle
  omega

/-- **A healthy run of today's ePBS engine is renewed in time.** -/
theorem engineRenews : EngineRenews r := fun _ _ _ hc h =>
  let ⟨o, _, _, _, _, H, a, ha, hr⟩ := renews hc (quorate hc h.healthy) h.service
  ⟨o, H, a, ha, ⟨hr.stayed, hr.old⟩, hr.good, hr.raised⟩

/-- **And it recovers in time.** -/
theorem engineRecovers : EngineRecovers r := by
  intro X gst s₀ hc h
  have hQ := quorate hc h.healthy
  obtain ⟨o, R, some', few, fine, H, a, ha, hren⟩ := renews hc hQ h.service
  have off := decided_few hc hQ
  obtain ⟨h1, h2, h3⟩ := TodayEpbsQuick.recovers V (Name r) onPayload ep.k ep.c _ slot Slots.Name.root _ (mail r) (decided r) justified (knows r) Set.univ (quick r) s₀ H a R some' few off hren
  exact ⟨o, a, ha, ⟨h1.safe, h1.live, h1.final⟩, h2, h3, TodayEpbsQuick.payloadsReturn V (Name r) onPayload ep.k ep.c _ slot Slots.Name.root _ (mail r) (decided r) justified (knows r) Set.univ (quick r) s₀ H a R some' few off hren,
    fun s hs => fine s (ha.1.trans hs)⟩

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.EpbsRun.fewOffend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.fewOffend

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineRecovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineRecovers
end
