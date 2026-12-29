module
public import ConsensusLeanLayers.Combined.TodayEpbsReset
public import ConsensusLeanLayers.Combined.TodayReset
public import ConsensusLeanLayers.Combined.TodayEpbsBacked
import ConsensusLeanLayers.Check.LeaderStops
public import ConsensusLeanLayers.Slots.EpbsGoodObligations
public import ConsensusLeanLayers.Slots.EpbsFinality
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsRunRecovery
import ConsensusLeanLayers.Slots.EpbsGrowing
import ConsensusLeanLayers.Slots.EpbsBacked
import ConsensusLeanLayers.Slots.EpbsBackedRuns
import ConsensusLeanLayers.Slots.EpbsKeepLocks
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsHeard
import ConsensusLeanLayers.Slots.EpbsReads
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLeanLayers.Slots.EpbsRunPremises
import ConsensusLeanLayers.Slots.EpbsRunSettling
import ConsensusLeanLayers.Framed.Glue
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLeanLayers.Slots.EpbsCatchUp

public section

/-! # A healthy run of today's ePBS engine meets the conditions of the renewal in time

As `TodayRunRenews` for Goldilocks, for any quorum rule. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs Finality TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run} [Ordered r] {X : ℕ+} {gst till : Time} {s₀ n : Nat}

/-- **The conditions under which a healthy run is renewed** (`Settling`), from the slot when readers are ready to a slot `n` that is over by the heal point. -/
theorem settling (hc : Faithful r) (hQ : Quorate r till) (h : ServiceRun r X gst s₀ till) (hn : time r (4 * n + 6) ≤ healFrom (epbsAdvert ep) r.2 .available X gst) {L enough} {honest' : Set V}
    (ht : Framed.Tied (record r) justified (knows r) L (heardRun r (catchUp r) (lookAhead r) 0) honest' enough)
    (stop : ∀ s p Q, (p, Q) ∈ (heardRun r (catchUp r) (lookAhead r) 0).leaders (s + 1) → Q.parent ∈ ((knows r p (4 * (s + 1))).limits (record r)).stop) :
    ∃ H, Today.Settling (fun X : Spot r => X.block.root) (TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r (catchUp r) (lookAhead r) 0) (record r) (knows r) (quick r) (heardRun r (catchUp r) (lookAhead r) 0) (mail r))
      (heardRun r (catchUp r) (lookAhead r) 0) (record r) justified (knows r) (honestBy r) (votes r) (outcome r (catchUp r) (lookAhead r) 0) s₀ H (X : Nat) n := by
  have ho := h.honest hc
  have hz : ∀ {t}, t ≤ 4 * n + 6 → time r t ≤ till := fun ht => ((time_mono ht).trans hn).trans h.reached
  obtain ⟨H, old, top⟩ := reached hc ho h le_rfl (rules hc) (binds hc hQ) ht
  exact ⟨H, {
    stayed := fun s _ v hv i hi hs => (Nat.lt_or_ge n i).elim .inr fun hin => .inl (stayed h s v hv i hi hs (hz (by omega)))
    old := old
    reached := top
    pairs := pairs hc ho
    recent := fun _ _ _ _ hX => by rw [heard_locks]; exact .inl (recent hc _ _ _ hX)
    agree := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => agree hc hQ h1 h2
    finalized := fun _ _ _ b _ p hp => finalized hc ho b p hp
    lifts := fun s _ _ p Q hl _ _ hJ => lifts hc hQ (catchUp r) (lookAhead r) 0 hl (stop s p Q hl) hJ
    counted := fun i hi hin => counted h i hi (hz (by omega))
    led := fun _ hs hX => led hc h hn hs hX }⟩

/-- **A timeout pays for the count, the turn and the way of a vote**, if it is one final slot distance long and six slots. -/
theorem pays (h : ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) : 6 + (ep.fgDelay : Nat) ≤ 4 * ep.timeout ∧ 8 ≤ 4 * ep.timeout := by
  have h2 := ep.two_le_fgSlots
  have e : (ep.fgDelay : Nat) = 4 * ep.fgSlots - 6 := rfl
  omega

omit [Nonempty V] [Ordered r] in
/-- **The renewal is over by the heal point.** -/
theorem room (h : ServiceRun r X gst s₀ till) (hn : n ≤ s₀ + Today.resetSlots ep.k (X : Nat) ep.timeout) : time r (4 * n + 6) ≤ healFrom (epbsAdvert ep) r.2 .available X gst := by
  rw [Today.resetSlots_eq] at hn
  exact (time_mono (by omega)).trans (by_heal h (n := 20 * ep.k + 32 * (X : Nat) + 16 * ep.timeout + 38) (by omega))

/-- **A healthy run meets every premise of the claim** `TodayEpbsQuick.BackedRenewsInTime`. -/
theorem meets (hc : Faithful r) (hQ : Quorate r till) (h : ServiceRun r X gst s₀ till) (hn : time r (4 * n + 6) ≤ healFrom (epbsAdvert ep) r.2 .available X gst) :
    let com := committee r (catchUp r) (lookAhead r) 0
    let R := heardRun r (catchUp r) (lookAhead r) 0
    let locks := TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c com (record r) (knows r) (quick r) R (mail r)
    TodayEpbsQuick.BackedRuns ep.k ep.c com slot Slots.Name.root R (mail r) (record r) justified (knows r) (counts r) (quick r) ∧ (∀ s, (com s).Nonempty) ∧ Today.FewOthers com R s₀ ∧
      Today.BackedGrowing com locks R (record r) justified (knows r) (honestBy r) (votes r) (counts r) tested s₀ (4 * n + 6) ∧ (outcome r (catchUp r) (lookAhead r) 0).GoodFrom s₀ n ∧
        ∃ H, Today.Settling (fun X : Spot r => X.block.root) locks R (record r) justified (knows r) (honestBy r) (votes r) (outcome r (catchUp r) (lookAhead r) 0) s₀ H (X : Nat) n := by
  intro com R locks
  have hΔ := r.1.ΔAC_pos
  have ready : max gst 0 + catchUp r + 1 ≤ time r (4 * s₀) := h.ready
  have c12 := catchUp_ge (r := r)
  have ho := h.honest hc
  obtain ⟨few, fine⟩ := service_good hc ho h.service
  have runs := heardBacked hc ho hQ.faulty (catchUp r) look_ahead (.inl le_rfl)
  have some : ∀ s, (com s).Nonempty := fun s => Set.nonempty_of_ncard_ne_zero (by
    rw [committee_card hc.exec]
    have : 0 < (params r).committeeSize := seats_pos
    omega)
  have others : ∀ s ≥ s₀, 2 * (R.others s).ncard < (com s).ncard := fun s hs => few s (h.ready.trans (time_mono (by omega)))
  exact ⟨runs, some, others, heard_backed (growing hc ho hQ h (hn.trans h.reached)), fun i h1 h2 => (fine i (h.ready.trans (time_mono (by omega))) (((time_mono (by omega)).trans (hn.trans h.reached)).trans h.service.within)).1,
    settling hc hQ h hn runs.tied.toTied fun s p Q hl => TodayEpbsQuick.leader_stops runs.toRuns some others (decided_few hc hQ) hl⟩

end Consensus.Layers.Slots.EpbsRun
end
