module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion

/-! # Healthy catch-up: honest readers are awake since the healthy start

Under Healthy from `g`, every validator honest at a represented time `u` has been awake
throughout `[max g 0, u]`: honesty at `u` is honesty at every earlier time, and Healthy
participation wakes every honest validator from `max g 0` on. So under `AlignedStart` of slot `s`
an honest reader at `u ≥ ts(s)` has been awake since a time at most `ts(s)`, which is the
catch-up hypothesis G3's `HonestRead` reader needs in place of `ReadyRead`. Once
`u ≥ max g 0 + cDur + 1` the reader is ready outright.

For now nothing uses `catchUp_of_alignedStart`. It is kept for the parked payment work; see
`docs/notes/epbs-economics-status.md`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- What the proofs need of a ready node: it has been awake for 12 delays. -/
theorem twelve_le_cDur : 12 * r.1.ΔAC ≤ (epbsSystem ep V).cDur (epbsContract ep) r :=
  Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (Nat.le_of_ble_eq_true rfl))
    r.1.ΔAC_pos.le

/-- What the healing time allows for the catch-up: 12 delays. -/
theorem cDur_le : (epbsSystem ep V).cDur (epbsContract ep) r ≤ 12 * r.1.ΔAC :=
  Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (Nat.le_of_ble_eq_true rfl))
    r.1.ΔAC_pos.le

/-- **An honest reader under Healthy has been awake since the healthy start.** -/
theorem awake_since_of_healthy {g : Time}
    (haw : ∀ v t, max g 0 ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t → r.1.awake v t = true)
    {v : V} {u : Time} (h : HonestRead r v u) :
    ((epbsSystem ep V).pt r).AwakeOnClosed v (max g 0) u := by
  intro w hw hwu
  refine haw v w hw (hwu.trans h.2.1) ?_
  intro hf
  exact h.2.2.1 (((epbsSystem ep V).pt r).faultyAt_mono hwu hf)

/-- **An honest reader under Healthy is ready once the catch-up has elapsed since the healthy
start.** -/
theorem readyRead_of_healthy {g : Time}
    (haw : ∀ v t, max g 0 ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t → r.1.awake v t = true)
    {v : V} {u : Time} (h : HonestRead r v u)
    (hu : max g 0 + (epbsSystem ep V).cDur (epbsContract ep) r + 1 ≤ u) :
    ReadyRead ep r v u := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun w hw hwu => awake_since_of_healthy haw h w ?_ hwu⟩
  have hgu : g ≤ u - (epbsSystem ep V).cDur (epbsContract ep) r - 1 := by
    rw [sub_sub, le_sub_iff_add_le, ← add_assoc]
    exact (add_le_add (add_le_add (le_max_left g 0) le_rfl) le_rfl).trans hu
  exact le_trans (max_le (le_max_of_le_right hgu) (le_max_left _ _)) hw

/-- **The catch-up under an aligned start.** Under `AlignedStart` of slot `s`, an honest reader at
a time `u` has been awake since a time at most `max (ts(s) − ΔAC) 0`, and is ready once
`u ≥ ts(s) + 12ΔAC + 1`. -/
theorem catchUp_of_alignedStart {s : Nat} (hA : AlignedStart ep r s) {v : V} {u : Time}
    (h : HonestRead r v u) :
    ((epbsSystem ep V).pt r).AwakeOnClosed v (max (4 * r.1.ΔAC * s - r.1.ΔAC) 0) u ∧
      (4 * r.1.ΔAC * s + 12 * r.1.ΔAC + 1 ≤ u → ReadyRead ep r v u) := by
  obtain ⟨⟨g, hg, hH⟩, -⟩ := hA
  have haw := hH.2.1.2
  have hle : max g 0 ≤ max (4 * r.1.ΔAC * s - r.1.ΔAC) 0 := max_le_max hg le_rfl
  refine ⟨fun w hw hwu => awake_since_of_healthy haw h w (hle.trans hw) hwu, fun hu => ?_⟩
  refine readyRead_of_healthy haw h ?_
  have hc := cDur_le (r := r)
  have hΔ := r.1.ΔAC_pos
  have hs : (0 : Time) ≤ 4 * r.1.ΔAC * s :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  exact (add_le_add (add_le_add (max_le (hg.trans (sub_le_self _ hΔ.le)) hs) hc) le_rfl).trans hu

end Consensus.EpbsGoldilocks

end
