module
public import ConsensusLeanTest.Layers.Slots.TodayRunHealthy
public import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryEarly
import ConsensusLean.Lemmas.Blocks.Facts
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
theorem same_cap {A : ContractAssumptions S} {cap : Capability}
    {X : (goldilocksAdvert A).Idx} (gst : Time) (hcap : cap ≠ .final) :
    (∀ a b, LedOn (shapeLeaders S) (goldilocksAdvert A) rho cap X a b →
      LedOn (shapeLeaders S) (goldilocksAdvert A) rho .available X a b) ∧
      healFrom (goldilocksAdvert A) rho cap X gst =
        healFrom (goldilocksAdvert A) rho .available X gst := by
  cases cap with
  | final => exact absurd rfl hcap
  | _ => exact ⟨fun _ _ => id, rfl⟩

omit [DecidableEq V] in
/-- The catch-up of 19 delays is more than a user needs to be able to ask. -/
theorem catch_up {A : ContractAssumptions S} :
    11 * E.ΔAC ≤ delays rho (goldilocksAdvert A).params.catchUp := by
  change 11 * E.ΔAC ≤ ((19 : Nat) : Time) * E.ΔAC
  have := E.ΔAC_pos
  push_cast
  linarith

/-- **A healthy run is mended in time**, with either setting of the switch. -/
theorem mended {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst W : Time}
    {s₀ : Nat} (hc : Clean S rho on) (hW : 4 * E.ΔAC ≤ W) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, ∃ a, InTime S rho A X gst s₀ a on ∧
      Mended S rho hn (delays rho (goldilocksAdvert A).params.catchUp) W s₀ a on := by
  cases on with
  | false => exact mended_off hc hW h
  | true => exact mended_early hc hW h

/-- **By the heal point outputs are on one chain and only grow**, from the count of some slot `p`
on. -/
theorem settles {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst : Time}
    {s₀ : Nat} (hc : Clean S rho on) (h : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, ∃ a p, InTime S rho A X gst s₀ a on ∧
      4 * p ≤ 4 * s₀ + 32 * S.k + 44 * (X.1 : Nat) + 24 * S.δt + 5 * A.signGap + slack on ∧
        time E (4 * p + 7) ≤ healFrom (goldilocksAdvert A) rho .available X gst ∧ a < p ∧
          Mended S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC) s₀ a on ∧
            Steady S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC) 0
              (p + 1) on := by
  cases on with
  | false => exact settles_off hc h
  | true => exact settles_early hc h

/-- **Transactions reach every ready reader.** -/
theorem engineHealthyLive : EngineHealthyLive S rho on := by
  intro A cap X gst hcap hc h hled x t t' hx ht hz v hv
  obtain ⟨e1, e2⟩ := same_cap (S := S) (rho := rho) (A := A) (X := X) gst hcap
  replace hled := e1 _ _ hled
  rw [e2] at ht
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have h3 : healFrom (goldilocksAdvert A) rho .available X gst ≤ rho.horizon := by
    have := E.ΔAC_pos
    have := Int.mul_nonneg (Int.natCast_nonneg (4 * (X.1 : Nat) + 9)) E.ΔAC_pos.le
    change _ + E.ΔAC + ((4 * (X.1 : Nat) + 9 : Nat) : Time) * E.ΔAC ≤ t' at ht
    have := le_max_right t (healFrom (goldilocksAdvert A) rho .available X gst)
    exact le_trans (by linarith) hz
  obtain ⟨s₀, L⟩ := ledRun h (PatternRecurrence.mono hled le_rfl h3) h3
  obtain ⟨o, a, ha, H⟩ := mended (hn := hn) hc le_rfl L
  exact H.toServed.txLive (brings_healed L H hled le_rfl) catch_up
    ((time_le (by omega)).trans ha.2) x t t' hx ht hz v hv

/-- **Users who are ready read a safe ledger.** -/
theorem engineHealedSafe : EngineHealedSafe S rho on := by
  intro A cap X gst hcap hc h hled
  obtain ⟨e1, e2⟩ := same_cap (S := S) (rho := rho) (A := A) (X := X) gst hcap
  rw [e2] at hled ⊢
  replace hled := e1 _ _ hled
  have safe : ∀ v : V, ∀ i, (Consensus.reads rho).InCuts
      (healFrom (goldilocksAdvert A) rho .available X gst) i →
        (Consensus.reads rho).ReadySafe (delays rho (goldilocksAdvert A).params.catchUp) .confirmed
          (healFrom (goldilocksAdvert A) rho .available X gst) := by
    rintro v i ⟨hi, hh⟩
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    have hz : rho.cutTime i ≤ rho.horizon := by
      cases i with
      | zero => exact hc.valid.horizon_nonneg
      | succ n =>
        obtain ⟨e, he⟩ : ∃ e, rho.events[n]? = some e := ⟨_, List.getElem?_eq_getElem hi⟩
        have hσ : rho.cutTime (n + 1) = e.time := by simp only [Model.Run.cutTime, he]
        exact hσ.trans_le (hc.valid.in_horizon e (List.mem_of_getElem? he)).2
    obtain ⟨s₀, L⟩ := ledRun h hled (hh.trans hz)
    obtain ⟨o, a, p, -, -, h2, -, -, F⟩ := settles (hn := hn) hc L
    exact F.readySafe catch_up (.inr ((time_le (by omega)).trans h2))
  exact ⟨fun u v i j hi => (safe v i hi).1 u v i j hi, fun v i j hi => (safe v i hi).2 v i j hi⟩

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineHealthyLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineHealthyLive

/-- info: 'Consensus.Layers.Slots.TodayRun.engineHealedSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineHealedSafe
end
