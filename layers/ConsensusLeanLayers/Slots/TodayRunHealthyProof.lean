module
import ConsensusLeanLayers.Slots.TodayRunCatchUp
public import ConsensusLeanLayers.Slots.TodayRunHealthy
public import ConsensusLeanLayers.Slots.TodayRunRecoveryEarly
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLeanLayers.Slots.TodayRunRecoveryProof
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The healthy guarantees of today's available output: the proof

By the heal point outputs are on one chain and only grow (`settles`), and from some slot before on
all nodes show the blocks of leaders (`mended`). `TodayRunReadSafe` makes this `ReadySafe` and
`TxLive`. Each is proved for both settings of the switch, in `TodayRunShownProof` and in
`TodayRunRecoveryEarly`. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-- A healthy run with leaders until the heal point, in the words of `ServiceRun`. -/
theorem ledRun {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx}
    {gst W till : Time}
    (h : Service (healthyAdvert A) rho W gst till)
    (hled : LedOn (shapeLeaders S) (healthyAdvert A) rho .available X
      (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho .available X gst))
    (hr : healFrom (healthyAdvert A) rho .available X gst ≤ till) :
    ∃ s₀, ServiceRun S rho A X gst s₀ W till := by
  have h0 : 0 ≤ readyFrom (healthyAdvert A) rho gst := by
    have := E.ΔAC_pos
    have := le_max_right gst 0
    rw [ready_eq]
    linarith [catchUp_ge (rho := rho)]
  obtain ⟨s₀, h1, h2⟩ := first_slot (E := E) h0
  exact ⟨s₀, h, hled, hr, h1, h2⟩

omit [DecidableEq V] in
/-- The available and the stable capability ask for the same leaders and start at the same time. -/
theorem same_cap {A : HealthyAssumptions S} {cap : Capability}
    {X : (healthyAdvert A).Idx} (gst : Time) (hcap : cap ≠ .final) :
    (∀ a b, LedOn (shapeLeaders S) (healthyAdvert A) rho cap X a b →
      LedOn (shapeLeaders S) (healthyAdvert A) rho .available X a b) ∧
      healFrom (healthyAdvert A) rho cap X gst =
        healFrom (healthyAdvert A) rho .available X gst := by
  cases cap with
  | final => exact absurd rfl hcap
  | _ => exact ⟨fun _ _ => id, rfl⟩

omit [DecidableEq V] in
/-- The catch-up is more than a user needs to be able to ask. -/
theorem catch_up :
    11 * E.ΔAC ≤ delays rho (goldilocksSleepyAdvert S).params.catchUp := by
  change 11 * E.ΔAC ≤ catchUp rho
  linarith [E.ΔAC_pos, catchUp_ge (rho := rho)]

/-- **A healthy run is mended in time**, with either setting of the switch. -/
theorem mended {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst W till : Time}
    {s₀ : Nat} (hc : Faithful S rho on) (hQ : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W)
    (h : ServiceRun S rho A X gst s₀ W till) :
    ∃ _ : Ordered S rho hn, ∃ a, InTime S rho A X gst s₀ a on ∧
      Mended S rho hn (delays rho (healthyAdvert A).params.catchUp) W s₀ a on := by
  cases on with
  | false => exact mended_off hc hQ hW h
  | true => exact mended_early hc hQ hW h

/-- **By the heal point outputs are on one chain and only grow**, from the count of some slot `p`
on. -/
theorem settles {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst W till : Time}
    {s₀ : Nat} (hc : Faithful S rho on) (hQ : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W)
    (h : ServiceRun S rho A X gst s₀ W till) :
    ∃ _ : Ordered S rho hn, ∃ a p, InTime S rho A X gst s₀ a on ∧
      4 * p ≤ 4 * s₀ + 20 * S.k + 36 * (X.1 : Nat) + 16 * S.δt + 5 * A.signGap + slack on ∧
        time E (4 * p + 7) ≤ healFrom (healthyAdvert A) rho .available X gst ∧ a < p ∧
          Mended S rho hn (delays rho (healthyAdvert A).params.catchUp) W s₀ a on ∧
            Steady S rho hn (delays rho (healthyAdvert A).params.catchUp) W 0
              (p + 1) on := by
  cases on with
  | false => exact settles_off hc hQ hW h
  | true => exact settles_early hc hQ hW h

/-- A run that is healthy to its end. -/
theorem whole {A : HealthyAssumptions S} {gst : Time}
    (h : Dynamic.HealthyService (healthyAdvert A) rho gst) :
    Service (healthyAdvert A) rho (4 * E.ΔAC) gst rho.horizon :=
  .of_healthy (Int.mul_nonneg (by norm_num) E.ΔAC_pos.le) le_rfl h

/-- **Transactions reach every ready reader**, for any quorum rule. -/
theorem serviceLive {A : HealthyAssumptions S} {cap : Capability} {X : (healthyAdvert A).Idx}
    {gst W till : Time} (hcap : cap ≠ .final) (hc : Faithful S rho on)
    (hQ : ∀ hn, Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W)
    (h : Service (healthyAdvert A) rho W gst till)
    (hr : healFrom (healthyAdvert A) rho cap X gst ≤ rho.horizon →
      healFrom (healthyAdvert A) rho cap X gst ≤ till)
    (hled : LedOn (shapeLeaders S) (healthyAdvert A) rho cap X
      (readyFrom (healthyAdvert A) rho gst) rho.horizon) :
    (reads rho).TxLive (delays rho (healthyAdvert A).params.catchUp) .confirmed
      (healFrom (healthyAdvert A) rho cap X gst)
      (delays rho ((healthyAdvert A).params.latency cap X)) := by
  intro x t t' hx ht hz v hv
  have latency : (healthyAdvert A).params.latency cap X = 4 * (X.1 : Nat) + 6 := by
    cases cap with
    | final => exact absurd rfl hcap
    | _ => rfl
  rw [latency] at ht
  obtain ⟨e1, e2⟩ := same_cap (S := S) (rho := rho) (A := A) (X := X) gst hcap
  replace hled := e1 _ _ hled
  rw [e2] at ht hr
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have h3 : healFrom (healthyAdvert A) rho .available X gst ≤ rho.horizon := by
    have := E.ΔAC_pos
    have := Int.mul_nonneg (Int.natCast_nonneg (4 * (X.1 : Nat) + 6)) E.ΔAC_pos.le
    change _ + E.ΔAC + ((4 * (X.1 : Nat) + 6 : Nat) : Time) * E.ΔAC ≤ t' at ht
    have := le_max_right t (healFrom (healthyAdvert A) rho .available X gst)
    exact le_trans (by linarith) hz
  obtain ⟨s₀, L⟩ := ledRun h (PatternRecurrence.mono hled le_rfl h3) (hr h3)
  obtain ⟨o, a, ha, H⟩ := mended (hn := hn) hc (hQ hn) hW L
  exact H.toServed.txLive (brings_healed L H hled le_rfl) catch_up
    ((time_le (by omega)).trans ha.2) x t t' hx ht hz v hv

/-- **Transactions reach every ready reader.** -/
theorem engineHealthyLive : EngineHealthyLive S rho on := fun _ _ _ _ hcap hc h hled =>
  serviceLive hcap hc.toFaithful (fun _ => quorate hc h) le_rfl (whole (healthy_service h)) id hled

/-- **Users who are ready read blocks on one chain from the heal point on**, and never go back, for
any quorum rule. -/
theorem serviceBlocks {A : HealthyAssumptions S} {cap : Capability} {X : (healthyAdvert A).Idx}
    {gst W till : Time} (hcap : cap ≠ .final) (hc : Faithful S rho on)
    (hQ : ∀ hn, Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W)
    (h : Service (healthyAdvert A) rho W gst till)
    (hr : healFrom (healthyAdvert A) rho cap X gst ≤ rho.horizon →
      healFrom (healthyAdvert A) rho cap X gst ≤ till)
    (hled : LedOn (shapeLeaders S) (healthyAdvert A) rho cap X
      (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho cap X gst)) :
    (chainTrace rho).ReadySafe (delays rho (healthyAdvert A).params.catchUp) .confirmed
      (healFrom (healthyAdvert A) rho cap X gst) := by
  obtain ⟨e1, e2⟩ := same_cap (S := S) (rho := rho) (A := A) (X := X) gst hcap
  rw [e2] at hled hr ⊢
  replace hled := e1 _ _ hled
  have safe : ∀ v : V, ∀ i, (Consensus.reads rho).InCuts
      (healFrom (healthyAdvert A) rho .available X gst) i →
        (chainTrace rho).ReadySafe (delays rho (healthyAdvert A).params.catchUp) .confirmed
          (healFrom (healthyAdvert A) rho .available X gst) := by
    rintro v i ⟨hi, hh⟩
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    have hz : rho.cutTime i ≤ rho.horizon := by
      cases i with
      | zero => exact hc.valid.horizon_nonneg
      | succ n =>
        obtain ⟨e, he⟩ : ∃ e, rho.events[n]? = some e := ⟨_, List.getElem?_eq_getElem hi⟩
        have hσ : rho.cutTime (n + 1) = e.time := by simp only [Model.Run.cutTime, he]
        exact hσ.trans_le (hc.valid.in_horizon e (List.mem_of_getElem? he)).2
    obtain ⟨s₀, L⟩ := ledRun h hled (hr (hh.trans hz))
    obtain ⟨o, a, p, -, -, h2, -, -, F⟩ := settles (hn := hn) hc (hQ hn) hW L
    exact F.blocksSafe catch_up (.inr ((time_le (by omega)).trans h2))
  exact ⟨fun u v i j hi => (safe v i hi).1 u v i j hi, fun v i j hi => (safe v i hi).2 v i j hi⟩

/-- **Users who are ready read a safe ledger**, for any quorum rule. -/
theorem serviceSafe {A : HealthyAssumptions S} {cap : Capability} {X : (healthyAdvert A).Idx}
    {gst W till : Time} (hcap : cap ≠ .final) (hc : Faithful S rho on)
    (hQ : ∀ hn, Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W)
    (h : Service (healthyAdvert A) rho W gst till)
    (hr : healFrom (healthyAdvert A) rho cap X gst ≤ rho.horizon →
      healFrom (healthyAdvert A) rho cap X gst ≤ till)
    (hled : LedOn (shapeLeaders S) (healthyAdvert A) rho cap X
      (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho cap X gst)) :
    (reads rho).ReadySafe (delays rho (healthyAdvert A).params.catchUp) .confirmed
      (healFrom (healthyAdvert A) rho cap X gst) :=
  readySafe_of_blocks (serviceBlocks hcap hc hQ hW h hr hled)

/-- **Users who are ready read a safe ledger.** -/
theorem engineHealedSafe : EngineHealedSafe S rho on := fun _ _ _ _ hcap hc h hled =>
  serviceSafe hcap hc.toFaithful (fun _ => quorate hc h) le_rfl (whole (healthy_service h)) id hled

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineHealthyLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineHealthyLive

/-- info: 'Consensus.Layers.Slots.TodayRun.engineHealedSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineHealedSafe
end
