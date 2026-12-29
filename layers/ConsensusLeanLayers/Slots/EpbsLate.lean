module
public import ConsensusLeanLayers.Slots.EpbsProgRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # When the locks of an ePBS node stay

After the count, 2 delays into a slot, a node changes no lock until the slot ends (`locks_late`). In
slot 0 it has none (`locks_start`). And a node that is up at its vote has voted by the count
(`up_voted`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V]

/-! ## The last vote -/

omit [Nonempty V] in
/-- Before slot `n` a node has not voted in it. -/
theorem voted_before (hv : (epbsSystem ep V).Valid r) (v : V) (n : Nat) : ∀ k ≤ cut r (4 * n), (Reads.atCut r v k).node.ac.voted < (n : Int) := by
  have hΔ := r.1.ΔAC_pos
  intro k
  induction k with
  | zero => exact fun _ => lt_of_lt_of_le (by decide : (-1 : Int) < 0) (Int.natCast_nonneg n)
  | succ k ih =>
    intro hk
    have h := ih (Nat.le_of_succ_le hk)
    by_cases hy : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = v
    swap
    · rw [(event_other (r := r) (y := v) (i := k) fun ev he h => hy ⟨ev, he, h⟩).2]; exact h
    obtain ⟨ev, hev, hy⟩ := hy
    by_cases hr : ∃ u, r.2.events[k]? = some (.restart v u)
    · obtain ⟨u, hu⟩ := hr
      rw [show (Reads.atCut r v (k + 1)).node.ac.voted = (Reads.atCut r v k).node.ac.voted from congrArg (fun N : NodeSt ep (Model.pubOf r.1) (card_pos v) => N.ac.voted) (event_path hv v hu rfl).2 |>.trans rfl]
      exact h
    have hp : ev.phase ≠ 0 := by
      cases ev with
      | restart w t => obtain rfl : w = v := hy; exact (hr ⟨t, hev⟩).elim
      | _ => nofun
    rcases (event_casts hv v k).head.grows with h1 | h1
    · exact h1.trans_lt h
    · refine h1.trans_lt (Int.ofNat_lt.2 ?_)
      have h2 := (event_between (T := 0) hv hev hp).2 (Nat.lt_of_succ_le hk)
      by_contra h3
      have h4 := (ProtocolBlocks.ts_le_iff_le_slot (paramsOf r v) (Family.cutTime_succ_mem hv (List.getElem?_eq_some_iff.1 hev).1).1 (n : Nat)).2 (Int.ofNat_le.2 (not_lt.1 h3))
      refine absurd h2 (not_lt.2 (le_of_eq_of_le ?_ h4))
      change ((4 * n : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((n : Nat) : Int)
      push_cast; ring

/-- **A node that is up at its vote** has voted when it counts. -/
theorem up_voted (hc : Faithful r) [Ordered r] {c W η : Time} {v : V} {s : Nat} (hu : v ∈ (run r c W η).up s 5) : (Reads.atCut r v (cut r (4 * s + 6))).node.ac.voted = ((s + 1 : Nat) : Int) := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  -- a vote noted in the slot stays
  have stay : ∀ {k}, k < cut r (4 * s + 6) → time r (4 * (s + 1)) ≤ evtTime r k → (Reads.atCut r v (k + 1)).node.ac.voted = ((s + 1 : Nat) : Int) → (Reads.atCut r v (cut r (4 * s + 6))).node.ac.voted = ((s + 1 : Nat) : Int) := by
    intro k h1 h2 h3
    refine voted_on hv (Nat.succ_le_of_lt h1) h3 fun l a b => ?_
    have hl : l < r.2.events.length := b.trans_le List.countP_le_length
    have he := List.getElem?_eq_getElem hl
    refine slot_at (h2.trans (evtTime_mono hv (by omega) hl)) ?_
    have h4 := (lt_cut hv he).1 b
    rw [← evtTime_of_getElem he] at h4
    have h5 : time r (4 * s + 6) < time r (4 * (s + 1 + 1)) := mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * s + 6 < 4 * (s + 1 + 1))) hΔ
    exact h4.elim (·.trans h5) fun h => h.1.trans_lt h5
  rcases hu with ⟨⟨hh, haw⟩, hhor⟩ | ⟨-, m, k, j, e, ℓ, he, hl, hlt, h1, h2, -⟩
  · have haw : ∀ u, time r (4 * s) ≤ u → u ≤ time r (4 * s + 5) → r.1.awake v u = true := haw
    have hh : r.2.point.HonestAt v (time r (4 * s + 5)) := hh
    have hhor : time r (4 * s + 5) ≤ r.2.horizon := hhor
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((show r.2.ExecutionValid from hv).tick_total v (time r (4 * s + 5)) (mul_nonneg (Int.natCast_nonneg _) hΔ.le) hhor hh (haw _ (time_mono (by omega)) le_rfl))
    have t5 : time r (4 * s + 5) = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + r.1.ΔAC := by unfold time; push_cast; ring
    have ht := evtTime_of_getElem hi
    have hil := (List.getElem?_eq_some_iff.1 hi).1
    have hj : (Reads.atCut r v i).node.ac.restartTime ≤ ((4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) : Time) : WithBot Time) := by
      rcases restartTime_atCut (r := r) v i with h | ⟨l, hli, u, hlu, h⟩ <;> rw [h]
      · exact bot_le
      refine WithBot.coe_le_coe.2 ?_
      have h3 : l < cut r (4 * s) := not_le.1 fun h3 => no_restart hv haw h3 ((evtTime_mono hv hli.le hil).trans_eq ht) u hlu
      have h4 := (lt_cut hv hlu).1 h3
      have h5 : u ≤ time r (4 * s) := h4.elim le_of_lt fun h => h.1.le
      refine h5.trans_eq ?_
      unfold time; push_cast; ring
    refine stay ((lt_cut hv hi).2 (.inl ?_)) ?_ (voted_at_deadline hv (m := s + 1) (by rw [← t5]; exact hi) hj)
    · exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * s + 5 < 4 * s + 6)) hΔ
    · rw [show evtTime r i = _ from ht]; exact time_mono (by omega)
  · obtain ⟨ev, hev, -, ht, h0, hh⟩ := call_event hv he
    have hr : ℓ.call ≠ .restart := by
      intro hr
      rw [(good_call hc he hl hh).2.2.1, hr] at h2
      exact h1 h2
    obtain ⟨hk, hnr, -⟩ := call_node hv he hl hr
    obtain ⟨-, h3, -⟩ := (call_votes hc he hl hr).2.2.resolve_left fun h => h1 (h.symm.trans h2)
    have hs : (params r).slot (evtTime r k) = s + 1 := by exact_mod_cast h3.symm.trans h2
    have h4 := ((event_steps hv v hnr).call_to h0 (fine_atCut hv v k h0 fun _ hi _ => evtTime_mono hv hi.le hk) he hl).2.2.1 (h2.trans (congrArg Int.ofNat hs.symm))
    refine stay ((lt_cut hv hev).2 (.inl ?_)) ?_ (h4.trans (congrArg Int.ofNat hs))
    · rw [ht]; exact hlt.trans_le (time_mono (by omega))
    · refine le_of_eq_of_le ?_ ((ProtocolBlocks.ts_le_iff_le_slot (params r) h0 (s + 1 : Nat)).2 (Int.ofNat_le.2 hs.ge))
      change ((4 * (s + 1) : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int)
      push_cast; ring

/-! ## Calls that leave the locks -/

section
variable {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

theorem optimistic_late (h : ¬ t < sp.ts (sp.slot t) + 2 * sp.Δ ∨ sp.slot t = 0) : (AC.optimistic sp A Φ t).locks = A.locks := by
  classical
  refine optimistic_none ?_
  unfold Confirmation.optimisticSelect
  dsimp only
  refine ite_eq_right fun h' => h.elim (fun h => h h'.2.2) fun h => absurd h'.2.1 (by omega)

/-- **From 2 delays on** no call but the count writes or moves a lock. -/
theorem step_late (k : Fin sp.n) (hΔ : 0 < sp.Δ) (h : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t) (c : (epbsAC sp).Call) (ht : c = .tick → t ≠ sp.ts (sp.slot t) + 2 * sp.Δ) : ((epbsAC sp).step k A Φ t c).1.locks = A.locks := by
  have try' : ∀ (A : State sp.n) (Φ : Frame sp.n), (AC.tryHead sp A Φ t k).1.locks = A.locks := fun A Φ => by
    rcases tries (A := A) (Φ := Φ) (t := t) k with h1 | ⟨⟨-, -, h1⟩, -⟩
    · rw [h1]
    · exfalso; linarith
  have opt : ∀ (A : State sp.n) (Φ : Frame sp.n), (AC.optimistic sp A Φ t).locks = A.locks := fun A Φ => optimistic_late (.inl (not_lt.2 h))
  have same := fun c => (taking_same A t c).2.2
  cases c with
  | message m => exact (try' _ _).trans ((opt _ _).trans (same (.message m)))
  | block B => exact (try' _ _).trans ((opt _ _).trans (same (.block B)))
  | tick =>
    change (AC.tick sp (eraseState A) (eraseFrame Φ) t k).1.locks = _
    unfold AC.tick
    dsimp only
    by_cases h1 : AC.joined sp (eraseState A) t
    · rw [ite_eq_right (not_not.2 h1), ite_eq_right fun h' => ?_, ite_eq_right (ht rfl)]
      · rfl
      · linarith
    · rw [ite_eq_left h1]; rfl
  | proposal =>
    obtain ⟨qs, hq, -⟩ := AC.proposal_eq sp (A := eraseState A) (Φ := eraseFrame Φ) (t := t)
    exact (congrArg State.locks hq).trans rfl
  | toFG => rfl
  | restart => rfl

/-- **In slot 0** there are no locks. -/
theorem step_start (k : Fin sp.n) (h : sp.slot t = 0) (hA : A.locks = []) (c : (epbsAC sp).Call) : ((epbsAC sp).step k A Φ t c).1.locks = [] := by
  have opt : ∀ (A : State sp.n) (Φ : Frame sp.n), (AC.optimistic sp A Φ t).locks = A.locks := fun A Φ => optimistic_late (.inr h)
  have try' : ∀ (A : State sp.n) (Φ : Frame sp.n), A.locks = [] → (AC.tryHead sp A Φ t k).1.locks = [] := fun A Φ hA => by
    rcases tries (A := A) (Φ := Φ) (t := t) k with h1 | ⟨-, U, ⟨q, rfl⟩, ⟨-, h1⟩ | ⟨-, x, d, h1⟩⟩ <;> rw [h1]
    · exact hA
    · change (AC.unlock sp A Φ t _ _).locks = []
      unfold AC.unlock AC.live
      dsimp only
      rw [hA]; rfl
    · refine (opt _ _).trans ?_
      change (AC.unlock sp A Φ t _ _).locks = []
      unfold AC.unlock AC.live
      dsimp only
      rw [hA]; rfl
  have same := fun c => ((taking_same A t c).2.2).trans hA
  cases c with
  | message m => exact try' _ _ ((opt _ _).trans (same (.message m)))
  | block B => exact try' _ _ ((opt _ _).trans (same (.block B)))
  | tick =>
    change (AC.tick sp (eraseState A) (eraseFrame Φ) t k).1.locks = _
    unfold AC.tick
    dsimp only
    split_ifs
    all_goals first
      | exact hA
      | exact try' _ _ hA
  | proposal =>
    obtain ⟨qs, hq, -⟩ := AC.proposal_eq sp (A := eraseState A) (Φ := eraseFrame Φ) (t := t)
    exact (congrArg State.locks hq).trans hA
  | toFG => exact hA
  | restart => exact hA
end

/-- **Events after the count** leave the locks, until the next slot, and each call finds them so. -/
theorem locks_late (hc : Faithful r) (v : V) {s k : Nat} (h1 : cut r (4 * s + 6) ≤ k) (h2 : k < cut r (4 * (s + 1 + 1))) (hn : r.2.events[k]? ≠ some (.tick v (time r (4 * s + 6)))) : (Reads.atCut r v (k + 1)).node.ac.locks = (Reads.atCut r v k).node.ac.locks ∧
    ∀ (j : Nat) e, (eventLog r v k)[j]? = some e → (e.acPre : State (Fintype.card V)).locks = (Reads.atCut r v k).node.ac.locks := by
  have hv := hc.exec
  have e6 : ∀ t, (params r).slot t = s + 1 → (params r).ts ((params r).slot t) + 2 * (params r).Δ = time r (4 * s + 6) := fun t ht => by
    rw [ht]
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC = ((4 * s + 6 : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  refine (event_thread hv v k).through (fun _ z => z.1 = (Reads.atCut r v k).node.ac.locks) rfl fun j e he hfg hI => ?_
  refine Eq.trans ?_ hI
  rcases hcut : e.cut with a | ℓ
  · exact congrArg Prod.fst (hfg fun a h => by rw [hcut] at h; cases h)
  obtain ⟨ev, hev, hy, hte, -, hh⟩ := call_event hv he
  change e.acPost.locks = e.acPre.locks
  rw [(good_call hc he hcut hh).2.2.1]
  by_cases hr : ℓ.call = .restart
  · rw [hr]; rfl
  obtain ⟨-, hnr, -⟩ := call_node hv he hcut hr
  have hp : ev.phase ≠ 0 := by
    cases ev with
    | restart w t => obtain rfl : w = v := hy; exact (hnr t hev).elim
    | _ => nofun
  have h3 := (event_between (T' := 0) hv hev hp).1 h1
  have hs : (params r).slot (evtTime r k) = s + 1 := slot_at ((time_mono (by omega)).trans h3) ((event_between (T := 0) hv hev hp).2 h2)
  refine step_late (sp := params r) _ r.1.ΔAC_pos ((e6 _ hs).trans_le h3) _ fun ht h => hn ?_
  rw [e6 _ hs] at h
  cases ev with
  | restart w t => exact absurd rfl hp
  | tick w t => obtain rfl : w = v := hy; rw [hev, ← h]; exact congrArg (fun t => some (Model.Event.tick w t)) hte
  | deliver w o t =>
    obtain rfl : w = v := hy
    exact ((event_path hv w hev rfl).calls he hcut).elim (fun h => absurd ht h.2) fun ⟨B, h⟩ => by rw [ht] at h; cases h

/-- No event in slot 0 writes a lock. -/
theorem start_late (hc : Faithful r) (v : V) {k : Nat} (hk : k < cut r (4 * (0 + 1))) (h : (Reads.atCut r v k).node.ac.locks = []) : (Reads.atCut r v (k + 1)).node.ac.locks = [] ∧
    ∀ (j : Nat) e, (eventLog r v k)[j]? = some e → (e.acPre : State (Fintype.card V)).locks = [] := by
  have hv := hc.exec
  refine (event_thread hv v k).through (fun _ z => z.1 = []) h fun j e he hfg hI => ?_
  rcases hcut : e.cut with a | ℓ
  · exact (congrArg Prod.fst (hfg fun a h => by rw [hcut] at h; cases h)).trans hI
  obtain ⟨ev, hev, hy, hte, h0, hh⟩ := call_event hv he
  change e.acPost.locks = []
  rw [(good_call hc he hcut hh).2.2.1]
  by_cases hr : ℓ.call = .restart
  · rw [hr]; exact hI
  obtain ⟨-, hnr, -⟩ := call_node hv he hcut hr
  have hp : ev.phase ≠ 0 := by
    cases ev with
    | restart w t => obtain rfl : w = v := hy; exact (hnr t hev).elim
    | _ => nofun
  exact step_start (sp := params r) _ (slot_at (by unfold time; simpa using h0) ((event_between (T := 0) hv hev hp).2 hk)) hI _

/-- **Before slot 1** a node has no locks. -/
theorem locks_start (hc : Faithful r) (v : V) : ∀ k ≤ cut r (4 * (0 + 1)), (Reads.atCut r v k).node.ac.locks = [] := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => exact fun hk => (start_late hc v (Nat.lt_of_succ_le hk) (ih (Nat.le_of_succ_le hk))).1

end Consensus.Layers.Slots.EpbsRun
end
