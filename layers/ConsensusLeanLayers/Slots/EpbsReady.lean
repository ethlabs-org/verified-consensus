module
public import ConsensusLeanLayers.Slots.EpbsRun
public import ConsensusLeanLayers.Slots.EpbsSound
public import ConsensusLeanLayers.Slots.EpbsBallots
import ConsensusLeanLayers.Slots.EpbsViews
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Every member of an ePBS committee that is on duty votes

Today's conditions count the members of a committee that are ready. They are on duty in the slot
(`World.onDuty`). The level counts those that vote. `duty_voter` says that whoever is on duty is
among them, and `ready_voter` says it of the ready members. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

theorem time_lt {T T' : Nat} (h : T < T') : time r T < time r T' := mul_lt_mul_of_pos_right (by exact_mod_cast h) r.1.ΔAC_pos

theorem time_nonneg (T : Nat) : 0 ≤ time r T := mul_nonneg (Int.natCast_nonneg T) r.1.ΔAC_pos.le

theorem time_add (T n : Nat) : time r (T + n) = time r T + (n : Time) * r.1.ΔAC := by unfold time; push_cast; ring

/-- The committee that is watched stays the same during a slot. -/
theorem watched_eq (c W η : Time) {s : Nat} {t : Time} (h1 : time r (4 * s) ≤ t) (h2 : t < time r (4 * s + 4)) :
    (epbsToday r c W η).watched t = (r.2.sel (.c1 s)).map r.2.key.toEmbedding := by
  have hΔ := r.1.ΔAC_pos
  have h4 : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have e0 : time r (4 * s) = (s : Time) * (4 * r.1.ΔAC) := by unfold time; push_cast; ring
  have e4 : time r (4 * s + 4) = ((s : Time) + 1) * (4 * r.1.ΔAC) := by unfold time; push_cast; ring
  have e : t / (4 * r.1.ΔAC) = s :=
    le_antisymm (Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul h4 (by rw [← e4]; exact h2))) (Int.le_ediv_of_mul_le h4 (by rw [← e0]; exact h1))
  change (r.2.sel (.c1 (t / (4 * r.1.ΔAC)).toNat)).map r.2.key.toEmbedding = _
  rw [e, Int.toNat_natCast]

/-- It is the committee of the slot. -/
theorem watched_same (c W η : Time) {s : Nat} {t : Time} (h1 : time r (4 * s) ≤ t) (h2 : t < time r (4 * s + 4)) :
    (epbsToday r c W η).watched t = (epbsToday r c W η).committee s :=
  (watched_eq c W η h1 h2).trans (watched_eq c W η (mul_le_mul_of_nonneg_right (by push_cast; linarith) r.1.ΔAC_pos.le) (time_lt (T := 4 * s + 2) (by omega))).symm

/-- What a node casts is a vote of the world. -/
theorem cast_votes_for (hc : Faithful r) (c W η : Time) {x : V} {k s : Nat} {y : HeadVote (Fintype.card V)} (h : CastIn (sp := paramsOf r x) (eventLog r x k) (.head y)) (hs : y.slot = s) : (epbsToday r c W η).Votes s x (evtTime r k) := by
  have hv := hc.exec
  have hsg : y.signer = r.2.ownKey x := ((event_casts hv x k).own _ h).1
  refine ⟨Wire.acObj (r.2.ownKey x) (.head y), .inl ?_, (released_iff hv (.inl ⟨y, rfl⟩)).2 ⟨k, rfl, h⟩⟩
  have e1 : EpbsToday.released r x (EpbsToday.ballot r s x) = y.target := by
    have h := released_head hv h
    rw [hs] at h
    exact h
  have e2 : EpbsToday.ballot r s x y.target = .head y := by unfold EpbsToday.ballot; rw [← hsg, ← hs]
  change _ = Wire.acObj (r.2.ownKey x) (EpbsToday.ballot r s x (EpbsToday.released r x (EpbsToday.ballot r s x)))
  rw [e1, e2]

/-- **A member on duty in a slot votes in it.** -/
theorem duty_voter (hc : Faithful r) {c W : Time} (η : Time) (h6 : 6 * r.1.ΔAC ≤ c) (hW : 0 ≤ W) {s : Nat} (hh : time r (4 * s + 2) ≤ r.2.horizon) :
    (epbsToday r c W η).onDuty s ⊆ (epbsToday r c W η).voters s := by
  classical
  intro x hx
  have hv := hc.exec
  have hx' : r.2.ExecutionValid := hv
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hK, hduty, haw⟩ := (World.mem_onDuty _).1 hx
  replace haw : ∀ u, max 0 (time r (4 * s + 2) - c - 1) ≤ u → u ≤ time r (4 * s + 1) → r.1.awake x u = true := haw
  have hhon : r.2.point.HonestAt x (time r (4 * s + 2)) := World.view_honest (w := epbsToday r c W η) hduty (le_add_of_nonneg_right hW) hh
  have h12 : time r (4 * s + 1) ≤ time r (4 * s + 2) := (time_lt (Nat.lt_succ_self _)).le
  have hhon1 : r.2.point.HonestAt x (time r (4 * s + 1)) := World.honest_mono (w := epbsToday r c W η) h12 hhon
  have hseat : r.2.ownKey x ∈ r.2.sel (.c1 s) := by
    have hK' : x ∈ (epbsToday r c W η).watched (time r (4 * s + 2)) := hK
    rw [watched_eq c W η (s := s) (t := time r (4 * s + 2)) (time_mono (by omega)) (time_lt (by omega))] at hK'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hK'
    have e : r.2.ownKey (r.2.key k) = k := r.2.key.symm_apply_apply k
    exact e.symm ▸ hk
  -- it is awake from the start of the slot before
  have haw1 : r.2.point.AwakeOnClosed x (time r (4 * (s - 1))) (time r (4 * s + 1)) := fun u a b => haw u (max_le ((time_nonneg _).trans a) (le_trans (by
    have h1 : time r (4 * s + 2) ≤ time r (4 * (s - 1) + 6) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * s + 2 ≤ 4 * (s - 1) + 6)) hΔ.le
    have h2 := time_add (r := r) (4 * (s - 1)) 6
    push_cast at h2
    linarith) a)) b
  have hle : time r (4 * (s - 1)) ≤ time r (4 * s + 1) := (time_lt (by omega)).le
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (hx'.tick_total x _ (time_nonneg _) (h12.trans hh) hhon1 (haw1 _ hle le_rfl))
  have hkl := (List.getElem?_eq_some_iff.1 hk).1
  have hj : (Reads.atCut r x k).node.ac.restartTime ≤ ((4 * r.1.ΔAC * ((s : Int) - 1) : Time) : WithBot Time) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rcases restartTime_atCut (r := r) x k with e | ⟨j, hj, u, hu, -⟩
      · rw [e]; exact bot_le
      · exfalso
        obtain ⟨h0, -, h1⟩ := hx'.restart_at_wake x u (List.mem_of_getElem? hu)
        have h2 := evtTime_mono hv hj.le hkl
        rw [evtTime_of_getElem hu, evtTime_of_getElem hk] at h2
        have h3 : time r (4 * (0 - 1)) ≤ u - 1 := by
          have e : time r (4 * (0 - 1)) = 0 := by unfold time; simp
          rw [e]; exact Int.le_sub_one_of_lt h0
        exact Bool.false_ne_true (h1.symm.trans (haw1 (u - 1) h3 ((Int.sub_le_self u (by decide)).trans h2)))
    · refine (restart_le_of_awake_tick hv hk haw1).trans (WithBot.coe_le_coe.2 (le_of_eq ?_))
      unfold time
      push_cast [Nat.cast_sub (Nat.succ_le_of_lt hs)]
      ring
  have eT : time r (4 * s + 1) = 4 * r.1.ΔAC * (s : Int) + r.1.ΔAC := by unfold time; push_cast; ring
  obtain ⟨a, j, hjk, hE, hsg, has⟩ := seat_casts_by_deadline hv (eT ▸ hk) hseat hj (eT ▸ hhon1)
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.1 hE
  have hkx : r.2.key a.signer = x := by rw [hsg]; exact r.2.key.apply_symm_apply x
  rw [hkx] at hq
  have hcast : CastIn (sp := paramsOf r x) (eventLog r x j) (.head a) := (Family.mem_talliesAt hv hq hqa).1
  refine World.mem_voters _ |>.2 ⟨hK, hduty, ⟨evtTime r j, (evtTime_mono hv hjk hkl).trans_eq (evtTime_of_getElem hk), cast_votes_for hc c W η hcast has⟩, .inr fun u a b => haw u a (b.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hΔ.le

/-- **A member that is ready 2 delays into a slot votes in it.** -/
theorem ready_voter (hc : Faithful r) {c W : Time} (η : Time) (h6 : 6 * r.1.ΔAC ≤ c) (hW : 0 ≤ W) {s : Nat} (hh : time r (4 * s + 2) ≤ r.2.horizon) :
    (epbsToday r c W η).ready s ⊆ (epbsToday r c W η).voters s := World.ready_duty.trans (duty_voter hc η h6 hW hh)

end Consensus.Layers.Slots.EpbsRun
end
