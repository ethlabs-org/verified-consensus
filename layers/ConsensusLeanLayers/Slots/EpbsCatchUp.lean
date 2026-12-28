module
public import ConsensusLeanLayers.Slots.EpbsGoodObligations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The certified catch-up of today's ePBS

The proofs read the certified number only as `catchUp`, and through the facts below: it is at least
12 delays and at most 19, and the healing time covers it and a margin. So they hold for every
certified number between these two, as in Goldilocks (`TodayRunCatchUp`). -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {gst : Time}

/-- What the proofs need of a node that is ready: 12 delays. -/
theorem catchUp_ge : 12 * r.1.ΔAC ≤ catchUp r := twelve_le_cDur

/-- What the bound on the renewal allows for the catch-up: 19 delays. -/
theorem catchUp_le : catchUp r ≤ 19 * r.1.ΔAC :=
  Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (Nat.le_of_ble_eq_true rfl)) r.1.ΔAC_pos.le

/-- When users are ready in a healthy run. -/
theorem ready_eq : readyFrom (epbsAdvert ep) r.2 gst = max gst 0 + catchUp r + 1 := by rfl

theorem ready_le {t : Time} (h : readyFrom (epbsAdvert ep) r.2 gst ≤ t) :
    max gst 0 + catchUp r + 1 ≤ t := h

/-- The heal point is the catch-up and this margin after the start of the healthy time, or later. -/
theorem heal_ge {cap : Capability} {X : ℕ+} :
    max gst 0 + catchUp r +
      ((24 * ep.k + 20 * ep.timeout + 36 * (X : Nat) + 64 : Nat) : Time) * r.1.ΔAC ≤
        healFrom (epbsAdvert ep) r.2 cap X gst := by
  have h : ((epbsAdvert ep).params.catchUp : Nat) +
      (24 * ep.k + 20 * ep.timeout + 36 * (X : Nat) + 64) ≤ (epbsAdvert ep).params.heal cap X := by
    simp only [epbsAdvert, Params.standard]
    omega
  have h := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h) r.1.ΔAC_pos.le
  change max gst 0 + (((epbsAdvert ep).params.catchUp : Nat) : Time) * r.1.ΔAC + _ ≤
    max gst 0 + (((epbsAdvert ep).params.heal cap X : Nat) : Time) * r.1.ΔAC
  rw [Nat.cast_add, add_mul] at h
  linarith

/-- The margin, less the slot in which users get ready, is over by the heal point. -/
theorem heal_after {cap : Capability} {X : ℕ+} {t : Time} {n : Nat}
    (h : t < readyFrom (epbsAdvert ep) r.2 gst + 4 * r.1.ΔAC)
    (hn : n ≤ 24 * ep.k + 20 * ep.timeout + 36 * (X : Nat) + 60) :
    t + (n : Time) * r.1.ΔAC ≤ healFrom (epbsAdvert ep) r.2 cap X gst := by
  have h3 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (Nat.add_le_add_right hn 4))
    r.1.ΔAC_pos.le
  have h4 := heal_ge (r := r) (gst := gst) (cap := cap) (X := X)
  rw [ready_eq] at h
  push_cast at h3 h4
  linarith [Int.lt_add_one_iff.1
    (show t < max gst 0 + catchUp r + 4 * r.1.ΔAC + 1 by linarith)]

end Consensus.Layers.Slots.EpbsRun
end
