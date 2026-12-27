module
public import ConsensusLeanTest.Layers.Slots.EpbsTimed
public import ConsensusLeanTest.Layers.Slots.EpbsLockChain
public import ConsensusLeanTest.Layers.Slots.EpbsShownObligations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # An ePBS node after any number of events

The level reads nodes at full delays. A user can ask a node after any event. Here the two are put
in order:
* `step_time`: the step of a moment is the full delay that has passed.
* `step_later`, `later_step`: after `i` events a node knows at least what it knew at the last full
  delay, and at most what it knows at a later one.
* `heads_step`: if it stayed awake it still has the votes that it had then.
* `acted`: a node that is asked has acted at the time of the moment, and so its tick is over. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-! ## Steps -/

theorem cutTime_up (hv : (epbsSystem ep V).Valid r) {i j : Nat} (h : i ≤ j) (hj : j ≤ r.2.events.length) : r.2.cutTime i ≤ r.2.cutTime j :=
  ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i j h hj

theorem cutTime_pos (hv : (epbsSystem ep V).Valid r) {i : Nat} (hi : i ≤ r.2.events.length) : 0 ≤ r.2.cutTime i := Family.cutTime_nonneg hv hi

/-- An event before a cut is no later than the cut, and one after it no earlier. -/
theorem event_side (hv : (epbsSystem ep V).Valid r) {i k : Nat} (hi : i ≤ r.2.events.length) (hk : k < r.2.events.length) :
    (k < i → evtTime r k ≤ r.2.cutTime i) ∧ (i ≤ k → r.2.cutTime i ≤ evtTime r k) :=
  ⟨fun h => cutTime_up hv (Nat.succ_le_of_lt h) hi, fun h => cutTime_up hv (h.trans (Nat.le_succ k)) hk⟩

section Steps
variable [Nonempty V]

omit [Nonempty V] in
theorem step_min (i : Nat) : step r i = step r (min i r.2.events.length) := by
  unfold step
  rw [min_assoc, min_self]

omit [Nonempty V] in
/-- After the last event nothing changes. -/
theorem atCut_min (v : V) (i : Nat) : Reads.atCut r v i = Reads.atCut r v (min i r.2.events.length) := by
  rcases le_total i r.2.events.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    unfold Reads.atCut Model.Run.stateBefore
    rw [List.take_of_length_le h, List.take_length]

omit [Nonempty V] in
/-- **The step of a moment** is the full delay that has passed. -/
theorem step_time (hv : (epbsSystem ep V).Valid r) {i : Nat} (hi : i ≤ r.2.events.length) : time r (step r i) ≤ r.2.cutTime i ∧ r.2.cutTime i < time r (step r i + 1) := by
  have hΔ := r.1.ΔAC_pos
  have e : ((step r i : Nat) : Int) = r.2.cutTime i / r.1.ΔAC := by
    unfold step
    rw [min_eq_left hi]
    exact Int.toNat_of_nonneg (Int.ediv_nonneg (cutTime_pos hv hi) hΔ.le)
  unfold time
  constructor
  · rw [e]; exact Int.ediv_mul_le _ hΔ.ne'
  · push_cast
    rw [e]; exact Int.lt_ediv_add_one_mul_self _ hΔ

omit [Nonempty V] in
theorem step_mono (hv : (epbsSystem ep V).Valid r) : Monotone (step r) := fun i j h => by
  unfold step
  exact Int.toNat_le_toNat (Int.ediv_le_ediv r.1.ΔAC_pos (cutTime_up hv (min_le_min_right _ h) (min_le_right _ _)))

/-- Between two moments of one slot all events are of this slot. -/
theorem slot_steps (hv : (epbsSystem ep V).Valid r) {i j s k : Nat} (hi : step r i / 4 = s) (hj : step r j / 4 = s) (hjl : j ≤ r.2.events.length) (h1 : i ≤ k) (h2 : k < j) : (params r).slot (evtTime r k) = s := by
  have hk := h2.trans_le hjl
  have a := (step_time hv (h1.trans hk.le)).1.trans ((event_side hv (h1.trans hk.le) hk).2 h1)
  have b := ((event_side hv hjl hk).1 h2).trans_lt (step_time hv hjl).2
  exact slot_at ((time_mono (by omega)).trans a) (b.trans_le (time_mono (by omega)))

/-- The slot of the clock. -/
theorem slot_step (hv : (epbsSystem ep V).Valid r) {i : Nat} (hi : i ≤ r.2.events.length) : (params r).slot (r.2.cutTime i) = step r i / 4 :=
  slot_at ((time_mono (by omega)).trans (step_time hv hi).1) ((step_time hv hi).2.trans_le (time_mono (by omega)))

omit [Nonempty V] in
/-- A cut before time `T` comes before the tick of `T`. -/
theorem before_cut (hv : (epbsSystem ep V).Valid r) {i T : Nat} (hi : i ≤ r.2.events.length) (h : r.2.cutTime i < time r T) : i ≤ cut r T := by
  rcases i with _ | k
  · exact Nat.zero_le _
  · have he := List.getElem?_eq_getElem hi
    exact (lt_cut hv he).2 (.inl (by rw [← evtTime_of_getElem he]; exact h))

omit [Nonempty V] in
/-- From time `T` until its tick there are only restarts, at this time. -/
theorem only_restarts (hv : (epbsSystem ep V).Valid r) {i k T : Nat} (hi : i ≤ r.2.events.length) (h : time r T ≤ r.2.cutTime i) (h1 : i ≤ k) (h2 : k < cut r T) {ev} (he : r.2.events[k]? = some ev) : ev.phase = 0 ∧ ev.time = time r T := by
  have a := (event_side hv hi (List.getElem?_eq_some_iff.1 he).1).2 h1
  rw [evtTime_of_getElem he] at a
  rcases (lt_cut hv he).1 h2 with b | b
  · exact absurd (h.trans a) (not_le.2 b)
  · exact b.symm

end Steps

/-! ## Restarts -/

section
variable [Nonempty V]

/-- **Over restarts** a node loses votes and nothing else. -/
theorem over_restarts (hv : (epbsSystem ep V).Valid r) (v : V) {i j : Nat} (hij : i ≤ j) (h : ∀ k, i ≤ k → k < j → ∀ ev, r.2.events[k]? = some ev → ev.phase = 0) :
    (cutAt r v j).fg = (cutAt r v i).fg ∧ ∃ hs ps t, (cutAt r v j).ac = { (cutAt r v i).ac with heads := hs, ptc := ps, restartTime := t } ∧ hs ⊆ (cutAt r v i).ac.heads := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨rfl, _, _, _, rfl, List.Subset.refl _⟩
  | succ j hij ih =>
    obtain ⟨h1, hs, ps, t, h2, h3⟩ := ih fun k a b => h k a (b.trans (Nat.lt_succ_self j))
    by_cases hy : ∃ ev, r.2.events[j]? = some ev ∧ ev.node = v
    swap
    · rw [show cutAt r v (j + 1) = cutAt r v j from by unfold cutAt; rw [(event_other (r := r) (y := v) (i := j) fun ev he h => hy ⟨ev, he, h⟩).2]]
      exact ⟨h1, hs, ps, t, h2, h3⟩
    obtain ⟨ev, he, hy⟩ := hy
    have hp := h j hij (Nat.lt_succ_self j) ev he
    have hj := (List.getElem?_eq_some_iff.1 he).1
    have p := event_path hv v he hy
    cases ev with
    | tick | deliver => cases hp
    | restart w u =>
      obtain rfl : w = v := hy
      have hf := fine_atCut hv w j (Family.cutTime_succ_mem hv hj).1 fun _ hi _ => evtTime_mono hv hi.le hj
      have e1 : (cutAt r w (j + 1)).ac = { eraseState (cutAt r w j).ac with heads := [], ptc := [], restartTime := u } := congrArg (fun M : NodeSt ep (Model.pubOf r.1) (card_pos w) => M.ac) p.2
      have e2 : (cutAt r w (j + 1)).fg = (cutAt r w j).fg := congrArg (fun M : NodeSt ep (Model.pubOf r.1) (card_pos w) => M.fg) p.2 |>.trans rfl
      have e3 : eraseState (cutAt r w j).ac = (cutAt r w j).ac := hf.erased
      refine ⟨e2.trans h1, [], [], u, ?_, List.nil_subset _⟩
      rw [e1, e3, h2]

/-! ## What a node keeps from cut to cut -/

/-- A node never forgets a block or a payload, and its root only climbs. -/
theorem later_cuts (hv : (epbsSystem ep V).Valid r) (v : V) {i j : Nat} (h : i ≤ j) : Later (cutAt r v i) (cutAt r v j) := by
  rcases h.eq_or_lt with rfl | h'
  · exact .refl
  · have h1 := (cuts_add hv v h).1
    have h2 := fgBeforeCall_F_anc (r := r) v 0 h'
    exact ⟨h2.1, h2.2, fun x hx => h1.2.1.1 x hx, fun x hx => h1.2.2.1 x hx⟩

/-- From an early vote to a later cut. -/
theorem Early.upto (hv : (epbsSystem ep V).Valid r) {v : V} {s k j : Nat} {m : Moment r} {e ℓ} (E : Early r v s m k j e ℓ) {n : Nat} (hk : k < n) :
    Later m (cutAt r v n) ∧ ((∀ l, k < l → l < n → ∀ u, r.2.events[l]? ≠ some (.restart v u)) → m.ac.heads ⊆ (cutAt r v n).ac.heads) := by
  obtain ⟨h1, h2⟩ := call_kept hv E.entry E.call E.move
  obtain ⟨h3, h4⟩ := cuts_add hv v (Nat.succ_le_of_lt hk)
  have h5 := fgBeforeCall_F_anc (r := r) v j hk
  rw [← before_fg v k j] at h5
  rw [E.is]
  exact ⟨⟨h5.1, h5.2, fun x hx => h3.2.1.1 x (h1.2.1.1 x hx), fun x hx => h3.2.2.1 x (h1.2.2.1 x hx)⟩, fun ha x hx => (h4 fun l a b => ha l (Nat.lt_of_succ_le a) b).1.1 x (h2.1.1 x hx)⟩

/-- **After `i` events** a node knows at least what the level reads at an earlier step. -/
theorem later_step (hv : (epbsSystem ep V).Valid r) (v : V) {i T : Nat} (hi : i ≤ r.2.events.length) (hT : time r T ≤ r.2.cutTime i) : Later (EpbsRun.at r v T) (cutAt r v i) := by
  rcases at_cases (r := r) v T with ⟨h1, he⟩ | ⟨-, h1⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv he
    obtain ⟨ev, hev, -⟩ := call_event hv E.entry
    have hk := (List.getElem?_eq_some_iff.1 hev).1
    refine (E.upto hv (not_le.1 fun h => ?_)).1
    exact absurd (hT.trans ((event_side hv hi hk).2 h)) (not_le.2 (E.before.trans_le (time_mono (by omega))))
  · rw [h1]
    rcases le_total (cut r T) i with h | h
    · exact later_cuts hv v h
    · obtain ⟨h2, hs, ps, t, h3, -⟩ := over_restarts hv v h fun k a b ev he => (only_restarts hv hi hT a b he).1
      change Later (cutAt r v (cut r T)) _
      exact ⟨h2 ▸ subset_rfl, by rw [h2]; exact .refl, fun x hx => by rw [h3] at hx; exact hx, fun x hx => by rw [h3] at hx; exact hx⟩

/-- **And at most** what it reads at a later one. -/
theorem step_later (hv : (epbsSystem ep V).Valid r) (v : V) {i T : Nat} (hi : i ≤ r.2.events.length) (hT : r.2.cutTime i < time r T) (h4 : T % 4 ≠ 1) : Later (cutAt r v i) (EpbsRun.at r v T) := by
  rw [at_eq h4]
  exact later_cuts hv v (before_cut hv hi hT)

/-- **A node that stayed awake** still has the votes that it had then. -/
theorem heads_step (hv : (epbsSystem ep V).Valid r) (v : V) {i T : Nat} (hi : i ≤ r.2.events.length) (hT : time r T ≤ r.2.cutTime i) (ha : ∀ u, time r (4 * (T / 4)) ≤ u → u ≤ r.2.cutTime i → r.1.awake v u = true) :
    (EpbsRun.at r v T).ac.heads ⊆ (cutAt r v i).ac.heads := by
  have hx := (show r.2.ExecutionValid from hv).toStructuralValid
  rcases at_cases (r := r) v T with ⟨h1, he⟩ | ⟨-, h1⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv he
    obtain ⟨ev, hev, -, ht, -⟩ := call_event hv E.entry
    have hk := (List.getElem?_eq_some_iff.1 hev).1
    have hki : k < i := not_le.1 fun h => absurd (hT.trans ((event_side hv hi hk).2 h)) (not_le.2 (E.before.trans_le (time_mono (by omega))))
    refine (E.upto hv hki).2 fun l h2 h3 u hu => ?_
    have hl := (List.getElem?_eq_some_iff.1 hu).1
    obtain ⟨-, hw⟩ := hx.restart_at_wake v u (List.mem_of_getElem? hu)
    have hu1 : evtTime r l = u := evtTime_of_getElem hu
    have hu2 : evtTime r k ≤ u := hu1 ▸ evtTime_mono hv h2.le hl
    have hu3 : u ≤ r.2.cutTime i := hu1 ▸ (event_side hv hi hl).1 h3
    -- a restart at the time of the vote would be before it
    have hne : evtTime r k ≠ u := fun e => by
      have hs := List.pairwise_iff_getElem.1 hx.sorted k l hk hl h2
      rw [(List.getElem?_eq_some_iff.1 hev).2, (List.getElem?_eq_some_iff.1 hu).2] at hs
      rcases hs with hs | ⟨-, hs⟩
      · exact absurd hs (not_lt.2 (ht.trans e).ge)
      · rcases E.sends with h | ⟨o, h⟩ <;> (rw [h] at hev; cases hev; exact Nat.not_succ_le_zero _ hs)
    have h4 := ha (u - 1) (E.start.trans (Int.le_sub_one_of_lt (hu2.lt_of_ne hne))) ((Int.sub_le_self u (by decide)).trans hu3)
    rw [hw.2] at h4
    cases h4
  · rw [h1]
    rcases le_total (cut r T) i with h | h
    · exact fun x hx => ((since_cut hv v h).2 _ (fun u a b => ha u ((time_mono (by omega)).trans a) b) fun k hk hkl => (event_side hv hi hkl).1 hk).1.1 x hx
    · obtain ⟨-, hs, ps, t, h3, h4⟩ := over_restarts hv v h fun k a b ev he => (only_restarts hv hi hT a b he).1
      change (cutAt r v (cut r T)).ac.heads ⊆ _
      rw [h3]
      exact h4

/-! ## The clock of a node -/

omit [Nonempty V] in
/-- **A node whose clock shows the time of the moment has acted then**, if it was awake just before. -/
theorem acted (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (h : (Reads.atCut r v i).time = r.2.cutTime i) (h0 : 0 < r.2.cutTime i) (ha : r.1.awake v (r.2.cutTime i - 1) = true) :
    ∃ k < i, ∃ ev, r.2.events[k]? = some ev ∧ ev.node = v ∧ ev.phase ≠ 0 ∧ ev.time = r.2.cutTime i := by
  by_contra hn
  push Not at hn
  have hx := (show r.2.ExecutionValid from hv).toStructuralValid
  suffices key : ∀ n ≤ i, 0 ≤ (Reads.atCut r v n).time ∧ (Reads.atCut r v n).time ≤ r.2.cutTime i - 1 by
    have := (key i le_rfl).2
    rw [h] at this
    linarith
  intro n hni
  induction n with
  | zero => exact ⟨le_rfl, show (0 : Int) ≤ _ by linarith⟩
  | succ n ih =>
    refine time_succ (fun ev he hy => ?_) (.inl (ih (Nat.le_of_succ_le hni)))
    have hnl := (List.getElem?_eq_some_iff.1 he).1
    have ht := evtTime_of_getElem he
    refine ⟨ht ▸ (Family.cutTime_succ_mem hv hnl).1, Int.le_sub_one_of_lt ((ht ▸ (event_side hv hi hnl).1 hni).lt_of_ne fun e => ?_)⟩
    by_cases hp : ev.phase = 0
    · cases ev with
      | tick | deliver => cases hp
      | restart w u =>
        obtain rfl : w = v := hy
        obtain ⟨-, hw⟩ := hx.restart_at_wake w u (List.mem_of_getElem? he)
        have h1 := hw.2
        rw [show u = r.2.cutTime i from e, ha] at h1
        cases h1
    · exact hn n hni ev he hy hp e

omit [Nonempty V] in
/-- A tick comes first among what a node does at its time. -/
private theorem tick_first (hv : (epbsSystem ep V).Valid r) {v : V} {i k : Nat} {T : Time} (hi : r.2.events[i]? = some (.tick v T)) {ev} (hk : r.2.events[k]? = some ev) (hy : ev.node = v) (hp : ev.phase ≠ 0) (ht : T ≤ ev.time) : i ≤ k := by
  by_contra h
  have hx := (show r.2.ExecutionValid from hv).toStructuralValid
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hk
  have hle : Model.Event.keyLe ev (.tick v T) := by
    have := List.pairwise_iff_getElem.1 hx.sorted k i h2 h1 (by omega)
    rwa [e1, e2] at this
  obtain ⟨h3, h4⟩ := hle.resolve_left (not_lt.2 ht)
  have : ev = .tick v T := by
    cases ev with
    | restart => exact absurd rfl hp
    | tick w u => obtain rfl : w = v := hy; obtain rfl : u = T := h3; rfl
    | deliver => exact absurd h4 (by decide : ¬ (2 : Nat) ≤ 1)
  have := (List.Nodup.getElem_inj_iff hx.nodup (hi := h1) (hj := h2)).1 (by rw [e1, e2, this])
  omega

omit [Nonempty V] in
/-- **So its tick at each step up to then is over.** -/
theorem ticked (hv : (epbsSystem ep V).Valid r) {v : V} {i T : Nat} (hi : i ≤ r.2.events.length) (h : (Reads.atCut r v i).time = r.2.cutTime i) (h0 : 0 < r.2.cutTime i) (ha : r.1.awake v (r.2.cutTime i - 1) = true) (hT : time r T ≤ r.2.cutTime i) :
    cut r T ≤ i ∧ ∀ l : Nat, i ≤ l → r.2.events[l]? ≠ some (.tick v (time r T)) := by
  obtain ⟨k, hk, ev, he, hy, hp, ht⟩ := acted hv hi h h0 ha
  constructor
  · by_contra hc
    rcases (lt_cut hv he).1 (hk.trans (not_le.1 hc)) with h1 | h1
    · exact absurd (hT.trans ht.ge) (not_le.2 h1)
    · exact hp h1.2
  · exact fun l hl hh => absurd (tick_first hv hh he hy hp (hT.trans ht.ge)) (not_le.2 (hk.trans_le hl))

end

end Consensus.Layers.Slots.EpbsRun
end
