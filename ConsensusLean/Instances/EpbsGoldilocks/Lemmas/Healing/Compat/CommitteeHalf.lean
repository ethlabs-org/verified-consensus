module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares

/-! # Fewer than half of each HEAD committee is faulty after the GST

`CommitteeHonestHalf r σ` from Healthy alone, for every `σ` whose slot starts at or after the GST.
The HEAD committee of slot `s` is the participation committee at every time of the slot
(`participationRole t = some (.c1 (slot t))`), in particular at the slot start `ts s`. So Healthy's
committee clause (`βK = 1/2`), applied at `ts s`, bounds the seats faulty by the horizon for every
slot that starts within the horizon. No horizon padding is needed: observing the committee at `ts s
+ Δ` instead would need `ts s + Δ ≤ horizon`. Stock Goldilocks states the committee bound directly
(Goldilocks/Statements, the `βK` clause of its healthy model). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Fewer than half of each HEAD committee from the GST's slot on is faulty** (Healthy alone):
for `σ` with `g ≤ ts σ`, every slot `s ≥ σ` starting within the horizon has fewer than half of
its HEAD committee faulty by the horizon (`seatHonestMajority_at` at the slot start). -/
theorem committeeHonestHalf_of_healthy_gst (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    {g : Time}
    (hH : HealthyFor r g)
    {σ : Nat} (hg : g ≤ 4 * r.1.ΔAC * σ) : CommitteeHonestHalf r σ := by
  rw [committeeHonestHalf_iff]
  intro s hs hsh
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcard := Compat.headCommittee_card hv s
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min Fintype.card_pos ep.headSeats_pos)
  have hσs : 4 * r.1.ΔAC * (σ : Int) ≤ 4 * r.1.ΔAC * s :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by linarith)
  have hs0 : (0 : Int) ≤ 4 * r.1.ΔAC * s := by positivity
  have hM := seatHonestMajority_iff.mp (seatHonestMajority_at hH (s := s) le_rfl
    (by linarith) (max_le (by linarith) hs0) hsh) hne
  rw [hcard] at hM
  exact hM

/-- **A drained slot is `2k + 8` slots past the GST's slot** (stock: `clean_window_timing_at`,
Goldilocks/Lemmas/Growing/Healing/Clean/Timing.lean:25-28, from `cutZ_lt_reset_at`): the reset's
signature is after the reset cut `ts(slot(max g 0) + 3)` (`ResetBound.cut_lt_reset`), and the
drain time is the signature's slot plus `2k + 5`. -/
theorem gstSlot_add_le_of_drained {g a : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh a u z) :
    ((max g 0) / (4 * r.1.ΔAC)).toNat + 2 * ep.k + 8 ≤ u := by
  have hdr := hD.drain
  have hlt := hD.bound.cut_lt_reset hD.reset.isReset
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  set q := ((max g 0) / (4 * r.1.ΔAC)).toNat
  change 4 * r.1.ΔAC * ((q + 3 : Nat) : Time) < a at hlt
  have hq : q + 3 ≤ (a / (4 * r.1.ΔAC)).toNat := by
    have h1 : ((q + 3 : Nat) : Time) * (4 * r.1.ΔAC) ≤ a := by
      rw [mul_comm]; exact hlt.le
    have h2 : ((q + 3 : Nat) : Int) ≤ a / (4 * r.1.ΔAC) := (Int.le_ediv_iff_mul_le hL).mpr h1
    have h3 := Int.toNat_le_toNat h2
    rwa [Int.toNat_natCast] at h3
  have hdr' : (a / (4 * r.1.ΔAC)).toNat + 2 * ep.k + 5 ≤ u := hdr
  omega

/-- **`g` is before every slot from `u − k` on, for a drained slot `u`.** -/
theorem gst_le_of_drained {g a : Time} {u : Nat} {z : Time} (hD : DrainedFrom r g rh a u z) :
    g ≤ 4 * r.1.ΔAC * ((u - ep.k : Nat) : Time) := by
  have h := gstSlot_add_le_of_drained hD
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  set q := ((max g 0) / (4 * r.1.ΔAC)).toNat
  have hq0 : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right g 0) hL.le
  have hlt : max g 0 < 4 * r.1.ΔAC * ((q + 1 : Nat) : Time) := by
    have := Int.lt_ediv_add_one_mul_self (max g 0) hL
    push_cast
    rw [Int.toNat_of_nonneg hq0]
    linarith
  have hmono : (4 * r.1.ΔAC * ((q + 1 : Nat) : Time)) ≤ 4 * r.1.ΔAC * ((u - ep.k : Nat) : Time) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : q + 1 ≤ u - ep.k)) hL.le
  linarith [le_max_left g 0]

/-- **Fewer than half of each HEAD committee from slot `u − k` on is faulty, for a drained slot
`u`** (`gst_le_of_drained`, `committeeHonestHalf_of_healthy_gst`): the committee premise of
`fastLocksComparable_of_high(_carry)` at an honest proposal of slot `u`. -/
theorem committeeHonestHalf_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedFrom r g rh a u z) :
    CommitteeHonestHalf r (u - ep.k) :=
  committeeHonestHalf_of_healthy_gst hv hD.healthy (gst_le_of_drained hD)

/-- `CommitteeHonestHalf` is inherited by later slots. -/
theorem CommitteeHonestHalf.mono {σ σ' : Nat} (h : CommitteeHonestHalf r σ) (hσ : σ ≤ σ') :
    CommitteeHonestHalf r σ' :=
  committeeHonestHalf_iff.mpr fun s hs hsh => committeeHonestHalf_iff.mp h s (hσ.trans hs) hsh

open Classical in
/-- An honest-majority committee has a horizon-honest seat. -/
theorem exists_honest_seat (hv : (epbsSystem ep V).Valid r) {σ s : Nat}
    (hF : CommitteeHonestHalf r σ) (hs : σ ≤ s) (hsh : 4 * r.1.ΔAC * s ≤ r.2.horizon)
    (hn : 0 < Fintype.card V) :
    ∃ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon := by
  have hM := committeeHonestHalf_iff.mp hF s hs hsh
  have hcard := Compat.headCommittee_card hv s
  have hpos : 0 < min (Fintype.card V) ep.headSeats := lt_min hn ep.headSeats_pos
  by_contra! hall
  have hf : ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) = r.2.sel (.c1 s) :=
    Finset.filter_true_of_mem hall
  rw [hf, hcard] at hM
  omega

end Consensus.EpbsGoldilocks

end
