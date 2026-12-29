module
public import ConsensusLeanLayers.Slots.TodayRunQuorum
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunCalls
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunSettling
public import ConsensusLeanLayers.Slots.TodayRunSteps
import ConsensusLeanLayers.Slots.TodayVoting
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLeanLayers.Slots.TodayRunCatchUp

public section

/-! # What holds in a healthy run of today's engine from the start

* **Its slots are good** (`healthyGood`), by `World.HealthyGood` and `goodRead`.
* **Few validators offend** (`fewOffend`). What offends in the text is slashable today, and two
  votes that an honest validator signed never are.
* **There is room** for the renewal before the heal point (`by_heal`).

Nothing here uses that the run is renewed. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

omit [DecidableEq V] in
/-- No committee is empty. -/
theorem committee_pos : 0 < (params (E := E) S hn).committeeSize := by
  have h0 : 0 < (pubOf E).n := hn
  change 0 < S.vote.committeeSize (pubOf E)
  unfold VoteBinding.committeeSize
  cases h : S.vote.participationKind with
  | none => exact h0
  | some k =>
    have := S.vote.committeeSize_pos (pubOf E) k h0
    cases h' : S.vote.kindSel (pubOf E) k <;> rw [h'] at this <;> dsimp only at this ⊢ <;>
      rw [h']
    · exact Finset.card_pos.2 this
    · exact lt_min this h0

omit [DecidableEq V] in
/-- The committee of today's regimes is the one that the world watches. -/
theorem watched_eq : committee rho = Today.watched S rho := by
  funext t
  unfold committee Today.watched
  rw [show (protoOf (compiled (goldilocks S)) E).participationRole t =
    S.vote.participationKind.map fun k => ShapeRole.duty (t / (4 * E.ΔAC)).toNat k from rfl]
  cases S.vote.participationKind <;> rfl

/-- **In the committees of a healthy run the ready ones outnumber the faulty.** -/
theorem half {A : HealthyAssumptions S} {W gst till : Time}
    (h : Service (healthyAdvert A) rho W gst till) :
    rho.point.SleepyIn (Today.watched S rho) (1 / 2) 0
      (delays rho (healthyAdvert A).params.catchUp) W (readyFrom (healthyAdvert A) rho gst)
        rho.horizon := by
  have := h.half
  rwa [watched_eq] at this

omit [DecidableEq V] in
/-- When readers are ready, the network has settled. -/
theorem settled_by {A : HealthyAssumptions S} {gst : Time} {t : Nat}
    (h : readyFrom (healthyAdvert A) rho gst ≤ time E t) : gst ≤ time E t := by
  have h1 : max gst 0 + catchUp rho + 1 ≤ time E t := h
  have c12 := catchUp_ge (rho := rho)
  linarith [le_max_left gst 0, E.ΔAC_pos]

/-- **The slots of the world of a healthy run are good**, for any quorum rule. A slot is also on
time as soon as its votes have arrived. -/
theorem worldGood (hn : 1 ≤ Fintype.card V) {A : HealthyAssumptions S}
    {X : (healthyAdvert A).Idx} {gst W till : Time} {s₀ : Nat} (hc : Faithful S rho on)
    (hW : 4 * E.ΔAC ≤ W) (h : ServiceRun S rho A X gst s₀ W till) {s : Nat} (hs : s₀ ≤ s)
    (hz : time E (4 * s + 2) ≤ rho.horizon) :
    (today S rho (delays rho (healthyAdvert A).params.catchUp) W 0).Good s ∧
      (today S rho (delays rho (healthyAdvert A).params.catchUp) W 0).OnTime s := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ := E.ΔAC_pos
  have hcat : 6 * E.ΔAC ≤ delays rho (healthyAdvert A).params.catchUp := by
    change 6 * E.ΔAC ≤ catchUp rho
    linarith [catchUp_ge (rho := rho)]
  have h0 : 0 ≤ W := by linarith
  have h1 := todaySends V E S rho _ W 0 hc.valid hc.signed hc.digests h0 hcat
  have h2 := todayUnforged V E S rho (delays rho (healthyAdvert A).params.catchUp) W 0 hc.valid
    hc.signed hc.digests
  have h3 := todayVoting V E S rho (delays rho (healthyAdvert A).params.catchUp) W 0 hc.valid
    hc.signed hc.digests
  have hK : ((today S rho (delays rho (healthyAdvert A).params.catchUp) W 0).committee
      s).Nonempty := by
    refine Finset.card_pos.1 ?_
    rw [← committee_size (hn := hn) _ _ _ hc s]
    exact committee_pos
  have hr : ∀ d, readyFrom (healthyAdvert A) rho gst ≤ time E (4 * s + d) := fun d =>
    h.ready.trans (time_le (by omega))
  exact ⟨World.goodFrom le_rfl h0 h1 h2 h3 h.service.sync (half h.service) (settled_by (hr 1))
      (hr 2) hz hK,
    World.onTimeFrom le_rfl h0 h1 h2 h3 h.service.sync (half h.service) (settled_by (hr 1)) (hr 2)
      hz hK⟩

/-- **The slots of a healthy run are good**, for any quorum rule. -/
theorem serviceGood [Ordered S rho hn] {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx}
    {gst W till : Time} {s₀ : Nat} (hc : Faithful S rho on) (hW : 4 * E.ΔAC ≤ W)
    (h : ServiceRun S rho A X gst s₀ W till) {s : Nat} (hs : s₀ ≤ s)
    (hz : time E (4 * s + 2) ≤ rho.horizon) :
    (outcomeOf on (healthyRun S rho hn A W on)).good s :=
  (goodReadWith _ W 0 hc s hz).2.2 (worldGood hn hc hW h hs hz).1

/-- What a healthy run asks beside the bound on the faulty. -/
theorem healthy_service {K : Advert} {gst : Time} (h : Healthy K rho gst) :
    Dynamic.HealthyService K rho gst := ⟨h.1, h.2.1.2, h.2.2.1, h.2.2.2⟩

/-- A healthy run with leaders, for any quorum rule. -/
theorem LedRun.service {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst : Time}
    {s₀ : Nat} (h : LedRun S rho A X gst s₀) {W : Time} (hW : 4 * E.ΔAC ≤ W) :
    ServiceRun S rho A X gst s₀ W rho.horizon :=
  ⟨.of_healthy ((Int.mul_nonneg (by norm_num) E.ΔAC_pos.le).trans hW) le_rfl
    (healthy_service h.healthy), h.led, h.reached, h.ready, h.first⟩

/-- **The slots of a healthy run are good.** -/
theorem healthyGood : HealthyGood S rho hn on :=
  fun _ _ _ _ _ hc hW h _ hs hz => serviceGood hc hW (h.service hW) hs hz

/-- In a healthy run of a fixed set all facts about the quorums hold. -/
theorem quorate {A : HealthyAssumptions S} {gst : Time} (hc : Clean S rho on)
    (h : Healthy (healthyAdvert A) rho gst) : Counted S rho hn := by
  refine stockCounted hc ?_
  have h1 : ((rho.faultyAt rho.horizon).card : ℚ) < 1 / 3 * (Fintype.card V : ℚ) := h.2.1.1
  have h2 : 3 * ((rho.faultyAt rho.horizon).card : ℚ) < Fintype.card V := by linarith
  exact_mod_cast h2

/-! ## Few offend -/

/-- **An honest validator does not offend.** -/
private theorem offends_faulty [Ordered S rho hn] (hc : Faithful S rho on) {v : V}
    (h : (text S rho hn).record.Offends v) : v ∈ rho.faultyAt rho.horizon := by
  by_contra hh
  obtain ⟨b, b', e, T, T', hne, ⟨x, ⟨-, B, -, ⟨hB, -⟩, hx⟩, p, hp, h1⟩,
    ⟨x', ⟨-, B', -, ⟨hB', -⟩, hx'⟩, h2⟩⟩ := h
  cases h1
  injection h2 with h2 h3
  injection h3 with h3 h4
  refine sign_safe hc hB hB' hx hx' hh
    ⟨rho.key.injective h2, .inl ⟨p, by rw [hp]; exact List.mem_singleton_self _, h3.symm, ?_⟩⟩
  rintro e
  exact hne (h4 ▸ e ▸ rfl)

/-- **Few validators offend in a healthy run.** -/
theorem fewOffend : FewOffend S rho hn on := by
  intro _ A gst W hc h
  have hf : 3 * (rho.faultyAt rho.horizon).card < Fintype.card V := by
    have h1 : ((rho.faultyAt rho.horizon).card : ℚ) < 1 / 3 * (Fintype.card V : ℚ) := h.2.1.1
    have h2 : 3 * ((rho.faultyAt rho.horizon).card : ℚ) < Fintype.card V := by linarith
    exact_mod_cast h2
  rw [Nat.card_eq_fintype_card]
  constructor
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left 3 ?_) hf
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard fun v hv => offends_faulty hc.toFaithful hv
  · have e : (healthyRun S rho hn A W on).honestᶜ = ↑(rho.faultyAt rho.horizon) :=
      Set.ext fun v => not_not
    rw [e, Set.ncard_coe_finset]
    omega

/-- Without a look-back only committee members vote or count among the others. -/
theorem members_in [Ordered S rho hn] {c W : Time} (s : Nat) :
    (run S rho hn c W 0 on).voters s ∪ (run S rho hn c W 0 on).others s ⊆
      ↑((today S rho c W 0).committee s) := by
  rintro x (hx | hx)
  · exact ((World.mem_voters _).1 hx).1
  · have hx : x ∈ World.others (today S rho c W 0) s := hx
    unfold World.others at hx
    rw [ite_eq_left (show World.back (today S rho c W 0) ≤ 0 from le_rfl)] at hx
    exact (Finset.mem_inter.1 hx).2

/-! ## The time -/

omit [Fintype V] [DecidableEq V] in
theorem time_add (m n : Nat) : time E (m + n) = time E m + (n : Time) * E.ΔAC := by
  unfold time
  push_cast
  ring

/-- **Slots up to the bound of `InTime`, and `X` more, are over by the heal point.** -/
theorem by_heal {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx}
    {gst W till : Time} {s₀ n : Nat} (h : ServiceRun S rho A X gst s₀ W till)
    (hle : n ≤ 24 * S.k + 36 * (X.1 : Nat) + 20 * S.δt + 5 * A.signGap + 52) :
    time E (4 * s₀ + n) ≤ healFrom (healthyAdvert A) rho .available X gst := by
  rw [time_add]
  exact heal_after h.first (by unfold healthyMargin; omega)

end Consensus.Layers.Slots.TodayRun
end
