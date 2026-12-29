module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyAssumptions
public import ConsensusLean.Instances.Goldilocks.Results.Spec.CanonicalTrace
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The certified catch-up of today's Goldilocks

A user is ready once its node has been awake for the certified catch-up. The proofs read this number
here and nowhere else. They need only that it is at least 12 delays and at most 19, and that the
healing time is the catch-up plus `healthyMargin`. So they hold for every certified number between
these two. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Goldilocks Goldilocks.AsChainShape

variable {V : Type} [Fintype V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {A : HealthyAssumptions S} {gst : Time}

/-- **The certified catch-up**, as a time. `healthyAdvert` has the same one (`ready_eq`). -/
@[expose] noncomputable def catchUp (rho : Run (compiled (goldilocks S)) E) : Time :=
  delays rho (goldilocksSleepyAdvert S).params.catchUp

/-- What the proofs need of a node that is ready: 12 delays. -/
theorem catchUp_ge : 12 * E.ΔAC ≤ catchUp rho :=
  Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (Nat.le_of_ble_eq_true rfl)) E.ΔAC_pos.le

/-- What the bound on the renewal allows for the catch-up: 19 delays. -/
theorem catchUp_le : catchUp rho ≤ 19 * E.ΔAC :=
  Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (Nat.le_of_ble_eq_true rfl)) E.ΔAC_pos.le

/-- When users are ready in a healthy run. -/
theorem ready_eq : readyFrom (healthyAdvert A) rho gst = max gst 0 + catchUp rho + 1 := by rfl

theorem ready_le {t : Time} (h : readyFrom (healthyAdvert A) rho gst ≤ t) :
    max gst 0 + catchUp rho + 1 ≤ t := h

/-- The heal point is the catch-up and the margin after the start of the healthy time. -/
theorem heal_eq {cap : Capability} {X : (healthyAdvert A).Idx} :
    healFrom (healthyAdvert A) rho cap X gst =
      max gst 0 + catchUp rho + (healthyMargin S A X.1 : Time) * E.ΔAC := by
  change max gst 0 + (((healthyCatchUp S A : Nat) + healthyMargin S A X.1 : Nat) : Time) * E.ΔAC =
    max gst 0 + ((healthyCatchUp S A : Nat) : Time) * E.ΔAC + _
  push_cast
  ring

/-- The margin, less the slot in which users get ready, is over by the heal point. -/
theorem heal_after {cap : Capability} {X : (healthyAdvert A).Idx} {t : Time} {n : Nat}
    (h : t < readyFrom (healthyAdvert A) rho gst + 4 * E.ΔAC)
    (hn : n + 4 ≤ healthyMargin S A X.1) :
    t + (n : Time) * E.ΔAC ≤ healFrom (healthyAdvert A) rho cap X gst := by
  have h3 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hn) E.ΔAC_pos.le
  rw [ready_eq] at h
  rw [heal_eq]
  generalize healthyMargin S A X.1 = m at h3 ⊢
  push_cast at h3
  linarith [Int.lt_add_one_iff.1
    (show t < max gst 0 + catchUp rho + 4 * E.ΔAC + 1 by linarith)]

end Consensus.Layers.Slots.TodayRun
end
