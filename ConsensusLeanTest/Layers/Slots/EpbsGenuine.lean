module
public import ConsensusLeanTest.Layers.Slots.EpbsBallots
public import ConsensusLeanTest.Layers.Slots.EpbsCalls
public import ConsensusLeanTest.Layers.Slots.EpbsLooks
public import ConsensusLeanTest.Layers.Slots.EpbsRunObligations
import ConsensusLeanTest.Layers.Slots.EpbsOwn
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

/-! # The votes behind an early confirmation of an ePBS run

* `held_genuine`, `quick_genuine`: a vote that a node has is of a voter or of one of the others, and
  a voter's vote is the one that it cast (`Quick.Rule.genuine`).
* `quick_own`: a node that stays awake still has the votes of an early confirmation
  (`Quick.Rule.own`).
* `quick_order`: a voter that has another's vote before its own comes later (`Quick.Rule.order`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-! ## Who votes -/

/-- The committee of a slot, by keys. -/
theorem mem_committee (c W η : Time) {s : Nat} {k : Fin (Fintype.card V)} (h : k ∈ r.2.sel (.c1 s)) : r.2.key k ∈ (epbsToday r c W η).committee s := by
  have hΔ := r.1.ΔAC_pos
  have e : ((((4 * s + 2 : Nat) : Time) * r.1.ΔAC) / (4 * r.1.ΔAC)).toNat = s := by
    rw [show ((4 * s + 2 : Nat) : Time) * r.1.ΔAC = 2 * r.1.ΔAC + 4 * r.1.ΔAC * (s : Time) by push_cast; ring, Int.add_mul_ediv_left _ _ (by linarith),
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]
    exact Int.toNat_natCast s
  change r.2.key k ∈ (r.2.sel (.c1 ((((4 * s + 2 : Nat) : Time) * r.1.ΔAC) / (4 * r.1.ΔAC)).toNat)).map r.2.key.toEmbedding
  rw [e]
  exact Finset.mem_map_of_mem _ h

/-- **A vote that a node has until its slot is counted** is of a voter or of one of the others, and a voter cast this vote. -/
theorem held_genuine (hc : Clean r) (c W η : Time) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) {z : V} {i s : Nat} (hi : i ≤ r.2.events.length) (ht : r.2.cutTime i ≤ time r (4 * s + 6))
    {y : HeadVote (Fintype.card V)} (h : Holds (Reads.atCut r z i).node.ac (.head y)) (hs : y.slot = s) :
    let w := epbsToday r c W η
    (r.2.key y.signer ∈ w.voters s ∨ r.2.key y.signer ∈ w.others s) ∧ (r.2.key y.signer ∈ w.voters s → w.vote s (r.2.key y.signer) = y.target ∧
      ∃ k < i, CastIn (sp := paramsOf r (r.2.key y.signer)) (eventLog r (r.2.key y.signer) k) (.head y)) := by
  classical
  intro w
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  set x := r.2.key y.signer with hx
  have hk : y.signer = r.2.ownKey x := (r.2.key.symm_apply_apply y.signer).symm
  have hK : x ∈ w.committee s := mem_committee c W η (hs ▸ held_seat hv h rfl)
  have hh : r.2.cutTime i ≤ r.2.horizon := by
    rcases i with _ | i
    · exact hc.valid.horizon_nonneg
    · exact (Family.cutTime_succ_mem hv hi).2
  have t6 : time r (4 * s + 6) = w.time s 2 + 4 * r.1.ΔAC := by
    change ((4 * s + 6 : Nat) : Time) * r.1.ΔAC = ((4 * s + 2 : Nat) : Time) * r.1.ΔAC + _
    push_cast; ring
  have t2 : w.time s 2 = w.time s 0 + 2 * r.1.ΔAC := by
    change ((4 * s + 2 : Nat) : Time) * r.1.ΔAC = ((4 * s + 0 : Nat) : Time) * r.1.ΔAC + _
    push_cast; ring
  have t1 : w.time s 1 = w.time s 0 + r.1.ΔAC := w.time_succ s 0
  have view : (w.view s).HonestAt x (w.time s 2) → r.2.point.HonestAt x (r.2.cutTime i) := fun hf =>
    World.view_honest hf (ht.trans (by rw [t6]; exact add_le_add_right hW _)) hh
  have cast : (w.view s).HonestAt x (w.time s 2) → ∃ k < i, CastIn (sp := paramsOf r x) (eventLog r x k) (.head y) := fun hf =>
    held_cast hv hi h (congrArg some hk) (view hf)
  refine ⟨?_, fun hx => ?_⟩
  · by_cases hf : (w.view s).HonestAt x (w.time s 2)
    · obtain ⟨k, hki, hcast⟩ := cast hf
      obtain ⟨-, m2, -, m4, -⟩ := (event_casts hv x k).own _ hcast
      have m2 : s = (paramsOf r x).slot (evtTime r k) := hs.symm.trans m2
      obtain ⟨hlt, hsend, -⟩ := cast_event hv hcast
      have ts : ∀ d : Nat, w.time s d = (paramsOf r x).ts (s : Nat) + d * r.1.ΔAC := fun d => by
        change ((4 * s + d : Nat) : Time) * r.1.ΔAC = 4 * r.1.ΔAC * ((s : Nat) : Int) + _
        push_cast; ring
      have h0 : w.time s 0 ≤ evtTime r k := by
        rw [ts, Nat.cast_zero, zero_mul, add_zero]
        exact (ProtocolBlocks.ts_le_iff_le_slot (paramsOf r x) (Family.cutTime_succ_mem hv hlt).1 _).2 (Int.ofNat_le.2 m2.le)
      have h1 : evtTime r k ≤ w.time s 1 := by
        rw [ts, Nat.cast_one, one_mul]
        rw [hs] at m4
        exact m4
      have hvote : w.vote s x = y.target := by
        have := released_head hv hcast
        rwa [hs] at this
      have hvt : ∃ t ≤ w.time s 1, w.Votes s x t := ⟨_, h1, _, .inl rfl, by
        rw [hvote]
        refine (released_iff hv (.inl ⟨_, rfl⟩)).2 ⟨k, rfl, ?_⟩
        rw [← hk, ← hs]; exact hcast⟩
      by_cases hlong : w.back ≤ 0 ∨ w.point.AwakeOnClosed x (max 0 (w.time s 2 - w.catchUp - 1)) (w.time s 0)
      · exact .inl (w.mem_voters.2 ⟨hK, hf, hvt, hlong⟩)
      right
      have hb0 : ¬ w.back ≤ 0 := fun h => hlong (.inl h)
      have hb2 : 2 * r.1.ΔAC ≤ w.back := hη.resolve_left hb0
      unfold World.others
      simp only [hb0, ite_false]
      refine Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _ ?_), hK⟩, fun hvo => hlong (World.voter_spec hvo).2.2.2⟩
      simp only [EnvPoint.awakeIn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, max_le ((w.time_nonneg s 0).trans h0) (by linarith), by linarith, hf, hsend.elim (fun h => hc.valid.tick_awake _ _ (List.mem_of_getElem? h)) fun ⟨_, h⟩ => hc.valid.deliver_awake _ _ _ (List.mem_of_getElem? h)⟩
    · right
      have hx' : x ∈ (w.view s).faultyAt (w.time s 2) := not_not.1 hf
      unfold World.others
      split_ifs with hb0
      · exact Finset.mem_inter.2 ⟨hx', hK⟩
      · exact Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨Finset.mem_union_right _ hx', hK⟩, fun hvo => hf (World.voter_spec hvo).2.1⟩
  · obtain ⟨k, hki, hcast⟩ := cast (World.voter_spec hx).2.1
    refine ⟨?_, k, hki, hcast⟩
    have := released_head hv hcast
    rwa [hs] at this

/-- **A voter has cast a vote for the slot.** -/
theorem voter_cast (hc : Clean r) (c W η : Time) (hW : 4 * r.1.ΔAC ≤ W) {s : Nat} {x : V} (hx : x ∈ (epbsToday r c W η).voters s) :
    ∃ k y, CastIn (sp := paramsOf r x) (eventLog r x k) (.head y) ∧ y.slot = s := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, hf, ⟨t, ht, m, hm, k, hs, ho⟩, -⟩ := World.voter_spec hx
  have t2 : (epbsToday r c W η).time s 2 = (epbsToday r c W η).time s 1 + r.1.ΔAC := (epbsToday r c W η).time_succ s 1
  obtain ⟨hk, hkt⟩ : k < r.2.events.length ∧ evtTime r k = t := hs.elim (fun h => ⟨(List.getElem?_eq_some_iff.1 h).1, evtTime_of_getElem h⟩) fun ⟨_, h⟩ => ⟨(List.getElem?_eq_some_iff.1 h).1, evtTime_of_getElem h⟩
  have hh : r.2.point.HonestAt x (r.2.cutTime (k + 1)) := World.view_honest hf (show evtTime r k ≤ _ + W by linarith) (Family.cutTime_succ_mem hv hk).2
  -- its vote is in what it sent
  have hin : Model.Obj.Contains m (Wire.acObj (r.2.ownKey x) (EpbsToday.ballot r s x ((epbsToday r c W η).vote s x))) := by
    rcases hm with rfl | ⟨k', τ, rfl⟩
    · exact Model.Obj.Contains.refl _
    · exact Model.Obj.Contains.step (List.mem_singleton_self _) (Model.Obj.Contains.refl _)
  obtain ⟨j, -, t', hs', hr⟩ := Model.Run.signed_seen_released (rho := r.2) hv hk (v := x) (u := x) ((Model.mem_closure_iff _ _).2 ⟨m, r.2.releasesAt_seen hs ho, hin⟩) hh (congrArg some (r.2.key.apply_symm_apply x))
  exact ⟨j, _, released_cast hv hs' hr (.inl ⟨_, rfl⟩) rfl, rfl⟩

/-! ## The moment of a check -/

/-- An event with a call of a node is one of this node. -/
theorem log_event {v : V} {k j : Nat} {e} (he : (eventLog r v k)[j]? = some e) : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = v := by
  by_contra hy
  rw [(event_other (r := r) (y := v) (i := k) fun ev h h' => hy ⟨ev, h, h'⟩).1] at he
  cases he

/-- The first tick of a node after 1 delay is before all else that it does then. -/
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

variable [Nonempty V]

/-- **A check in event `k`**: its votes stay in the pool until the end of the event, and if the node has not voted it is the moment of a call. -/
theorem check_in (hv : (epbsSystem ep V).Valid r) {v : V} {k : Nat} {m : Moment r} (hm : m ∈ checks r v k) :
    k < r.2.events.length ∧ (∀ u, r.2.events[k]? ≠ some (.restart v u)) ∧ m.ac.heads ⊆ (Reads.atCut r v (k + 1)).node.ac.heads ∧
      ((Reads.atCut r v k).node.ac.voted = ((params r).slot (evtTime r k) : Int) → m.ac.voted = ((params r).slot (evtTime r k) : Int)) ∧
      (m.ac.voted = ((params r).slot (evtTime r k) : Int) ∨ ∃ j e ℓ, (eventLog r v k)[j]? = some e ∧ e.cut = .ac ℓ ∧ (ℓ.call ≠ .restart ∧ ℓ.call ≠ .tick) ∧ m = { before r v k j with ac := taking e.acPre (evtTime r k) ℓ.call }) := by
  obtain ⟨j, e, ℓ, he, hl, h⟩ := mem_checks.1 hm
  have hk : k < r.2.events.length := by
    by_contra hk
    rw [(event_other (r := r) (y := v) (i := k) fun ev he => absurd (List.getElem?_eq_some_iff.1 he).1 hk).1] at he
    cases he
  have hnr : ∀ u, r.2.events[k]? ≠ some (.restart v u) := by
    intro u hu
    have p := (event_path hv v hu rfl).1
    rw [p] at he
    rcases j with _ | j
    · cases Option.some.inj he
      cases hl
      rcases h with ⟨⟨x, h⟩ | ⟨B, h⟩, -⟩ | ⟨x, hx, -⟩
      · cases h
      · cases h
      · cases hx
    · cases he
  have h0 := (Family.cutTime_succ_mem hv hk).1
  have hf := fine_atCut hv v k h0 fun _ hi _ => evtTime_mono hv hi.le hk
  have s := event_steps hv v hnr
  obtain ⟨c1, -, -, c2⟩ := s.call_to h0 hf he hl
  have c3 := (s.call_from he hl).1
  refine ⟨hk, hnr, ?_⟩
  rcases h with ⟨hcall, rfl⟩ | ⟨x, hx, y, hy, rfl⟩
  · have hr : ℓ.call ≠ .restart ∧ ℓ.call ≠ .tick := by rcases hcall with ⟨x, h⟩ | ⟨B, h⟩ <;> rw [h] <;> exact ⟨nofun, nofun⟩
    exact ⟨c1, fun h => c3.elim (·.trans h) id, .inr ⟨j, e, ℓ, he, hl, hr, rfl⟩⟩
  · obtain ⟨c4, c5⟩ := c2 x hx y hy
    have hvo : (AC.receive (params r) x.readPoint (evtTime r k) (.head y)).voted = ((params r).slot (evtTime r k) : Int) := (receive_guards x.readPoint (.head y)).1.trans c4
    exact ⟨c5, fun _ => hvo, .inl hvo⟩

/-- **A node that has voted in a slot has done so for the rest of the slot.** -/
theorem voted_on (hv : (epbsSystem ep V).Valid r) {v : V} {s i k : Nat} (hik : i ≤ k) (h : (Reads.atCut r v i).node.ac.voted = (s : Int)) (hs : ∀ j, i ≤ j → j < k → (params r).slot (evtTime r j) = s) :
    (Reads.atCut r v k).node.ac.voted = (s : Int) := by
  induction k, hik using Nat.le_induction with
  | base => exact h
  | succ k hik ih =>
    have h1 := ih fun j a b => hs j a (b.trans (Nat.lt_succ_self k))
    rcases (event_casts hv v k).head.grows with h2 | h2
    · exact h2.trans h1
    · exact h2.trans (congrArg Int.ofNat (hs k hik (Nat.lt_succ_self k)))

/-- The slots of events are in order. -/
theorem slot_between (hv : (epbsSystem ep V).Valid r) {i j k s : Nat} (hij : i ≤ j) (hjk : j ≤ k) (hk : k < r.2.events.length) (h1 : (params r).slot (evtTime r i) = s) (h2 : (params r).slot (evtTime r k) = s) : (params r).slot (evtTime r j) = s := by
  have mono : ∀ {a b}, a ≤ b → b < r.2.events.length → (params r).slot (evtTime r a) ≤ (params r).slot (evtTime r b) := fun {a b} hab hb => ProtocolBlocks.slot_mono (params r) (Family.cutTime_succ_mem hv (hab.trans_lt hb)).1 (evtTime_mono hv hab hb)
  exact le_antisymm (h2 ▸ mono hjk hk) (h1 ▸ mono hij (hjk.trans_lt hk))

omit [Nonempty V] in
theorem time_le {T T' : Nat} (h : T ≤ T') : time r T ≤ time r T' := mul_le_mul_of_nonneg_right (by exact_mod_cast h) r.1.ΔAC_pos.le

/-- An early confirmation comes before 2 delays into its slot. -/
theorem finds_time {m : Moment r} {t : Time} {s : Nat} {x : Node} (hs : (params r).slot t = s) (hx : finds t m = some x) : t < time r (4 * s + 2) := by
  have := (finds_some hx).2.2
  rw [hs] at this
  refine this.trans_eq ?_
  change 4 * r.1.ΔAC * ((s : Nat) : Int) + 2 * r.1.ΔAC = ((4 * s + 2 : Nat) : Time) * r.1.ΔAC
  push_cast; ring

/-- **After 1 delay a node that takes part has voted**, except in its tick at that time. -/
theorem late_voted (hv : (epbsSystem ep V).Valid r) {v : V} {s k j : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart) (hnt : ℓ.call ≠ .tick)
    (hs : (params r).slot (evtTime r k) = s) (ht : time r (4 * s + 1) ≤ evtTime r k) (hj : AC.joined (params r) (taking (sp := params r) e.acPre (evtTime r k) ℓ.call) (evtTime r k)) (haw : r.1.awake v (time r (4 * s + 1)) = true) :
    (taking (sp := params r) e.acPre (evtTime r k) ℓ.call).voted = (s : Int) := by
  have hΔ := r.1.ΔAC_pos
  have t1 : time r (4 * s + 1) = 4 * r.1.ΔAC * (s : Int) + r.1.ΔAC := by unfold time; push_cast; ring
  obtain ⟨ev, hev, hy⟩ := log_event he
  have hk := (List.getElem?_eq_some_iff.1 hev).1
  have hh : r.2.point.HonestAt v (time r (4 * s + 1)) := by
    refine fun hf => ?_
    have h := r.2.point.faultyAt_mono ht hf
    rw [evtTime_of_getElem hev, ← hy] at h
    exact (show r.2.ExecutionValid from hv).honest_only ev (List.mem_of_getElem? hev) h
  have hnr : ∀ u, r.2.events[k]? ≠ some (.restart v u) := by
    intro u hu
    have p := event_path hv v hu rfl
    rw [p.1] at he
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? he)
    cases hl
    exact hr rfl
  have hp : ev.phase ≠ 0 := by
    cases ev with
    | restart w t => obtain rfl : w = v := hy; exact absurd hev (hnr t)
    | tick | deliver => nofun
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((show r.2.ExecutionValid from hv).tick_total v (time r (4 * s + 1)) (mul_nonneg (Int.natCast_nonneg _) hΔ.le) (ht.trans (Family.cutTime_succ_mem hv hk).2) hh haw)
  have hik := tick_first hv hi hev hy hp (evtTime_of_getElem hev ▸ ht)
  have hil := (List.getElem?_eq_some_iff.1 hi).1
  have hst : (params r).slot (time r (4 * s + 1)) = s := ProtocolBlocks.slot_of_mem (params r) s (by rw [t1]; change 4 * r.1.ΔAC * (s : Int) ≤ _; linarith) (by
    rw [t1]; change _ < 4 * r.1.ΔAC * ((s + 1 : Nat) : Int); push_cast; linarith)
  have hsi : (params r).slot (evtTime r i) = s := (congrArg (params r).slot (evtTime_of_getElem hi)).trans hst
  have hts : ((params r).ts ((s : Int) - 1) : Time) = 4 * r.1.ΔAC * ((s : Int) - 1) := rfl
  unfold AC.joined at hj
  rw [hs] at hj
  have hj := (((event_steps hv v hnr).call_from he hl).2.1.symm.le).trans hj
  -- a restart after the deadline would be too late to take part
  have since : ∀ l, i ≤ l → l ≤ k → (Reads.atCut r v l).node.ac.restartTime = (Reads.atCut r v i).node.ac.restartTime ∨ ((time r (4 * s + 1) : Time) : WithBot Time) ≤ (Reads.atCut r v l).node.ac.restartTime := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => exact fun _ => .inl rfl
    | succ l hl ih =>
      intro hlk
      by_cases h : ∃ t, r.2.events[l]? = some (.restart v t)
      · obtain ⟨t, h⟩ := h
        refine .inr ?_
        rw [restart_since hv h, show t = evtTime r l from (evtTime_of_getElem h).symm]
        refine WithBot.coe_le_coe.2 ?_
        rw [show time r (4 * s + 1) = evtTime r i from (evtTime_of_getElem hi).symm]
        exact evtTime_mono hv hl (by omega)
      · rw [event_since hv v fun t h' => h ⟨t, h'⟩]
        exact ih (by omega)
  have hj' : (Reads.atCut r v i).node.ac.restartTime ≤ (((params r).ts ((s : Int) - 1) : Time) : WithBot Time) := by
    rcases since k hik le_rfl with h | h
    · rw [← h]; exact hj
    · have h := WithBot.coe_le_coe.1 (h.trans hj)
      rw [t1, hts] at h
      exfalso; linarith
  rcases hik.lt_or_eq with hlk | rfl
  · have h4 := (event_steps hv v hnr).call_from he hl
    have h3 := voted_at_deadline hv (m := s) (by rw [← t1]; exact hi) hj'
    exact h4.1.elim (·.trans (voted_on hv (Nat.succ_le_of_lt hlk) h3 fun l a b => slot_between hv (i := i) (by omega) b.le hk hsi hs)) (·.trans (congrArg Int.ofNat hs))
  · exact (deadline_call hv hi (by rw [show (paramsOf r v).slot (time r (4 * s + 1)) = s from hst]; exact t1) (by unfold AC.joined; rw [show (paramsOf r v).slot (time r (4 * s + 1)) = s from hst]; exact hj') he hl hnt).trans (congrArg Int.ofNat hst)

/-- **An awake node keeps the votes of a check** from the event of the check on. -/
private theorem check_kept (hv : (epbsSystem ep V).Valid r) {v : V} {s k : Nat} {T : Time} {m : Moment r} (hm : m ∈ checks r v k) (hs : (params r).slot (evtTime r k) = s)
    (ha : ∀ u, time r (4 * s) ≤ u → u ≤ T → r.1.awake v u = true) {i : Nat} (hi : k < i) (hT : ∀ l < i, l < r.2.events.length → evtTime r l ≤ T) :
    cut r (4 * s) ≤ k ∧ m.ac.heads ⊆ (Reads.atCut r v i).node.ac.heads := by
  obtain ⟨hk, hnr, hin, -⟩ := check_in hv hm
  have hcut : cut r (4 * s) ≤ k := not_lt.1 fun h => by
    obtain ⟨j, e, ℓ, he, -⟩ := mem_checks.1 hm
    obtain ⟨ev, hev, hy⟩ := log_event he
    have ht := evtTime_of_getElem hev
    have h1 : time r (4 * s) ≤ ev.time := by
      rw [← ht]
      refine le_trans (le_of_eq ?_) ((ProtocolBlocks.ts_le_iff_le_slot (params r) (Family.cutTime_succ_mem hv hk).1 s).2 (Int.ofNat_le.2 hs.ge))
      change ((4 * s : Nat) : Time) * r.1.ΔAC = 4 * r.1.ΔAC * ((s : Nat) : Int)
      push_cast; ring
    rcases (lt_cut hv hev).1 h with h | ⟨-, h⟩
    · exact absurd h1 (not_le.2 h)
    · cases ev with
      | restart w t => obtain rfl : w = v := hy; exact hnr t hev
      | tick | deliver => cases h
  refine ⟨hcut, fun x hx => ((cuts_add hv v (Nat.succ_le_of_lt hi)).2 fun l a b u he => ?_).1.1 x (hin hx)⟩
  exact no_restart hv ha (by omega) (hT l b (List.getElem?_eq_some_iff.1 he).1) u he

/-! ## The fields of the rule -/

variable [Ordered r]

/-- What an early confirmation is. -/
theorem quick_facts {v : V} {s : Nat} {w : Write V (Spot r)} (h : w ∈ (quick r).all v s) : ∃ d k m x, (d = 1 ∧ m.ac.voted ≠ (s : Int) ∨ d = 2 ∧ m.ac.voted = (s : Int)) ∧ k < r.2.events.length ∧ (params r).slot (evtTime r k) = s ∧
    m ∈ checks r v k ∧ finds (evtTime r k) m = some x ∧ evtTime r k < time r (4 * s + 2) ∧ w = write m s d x := by
  obtain ⟨d, -, h⟩ := mem_all h
  obtain ⟨k, hk, hs, m, hm, hd, x, hx, rfl⟩ := mem_quick.1 h
  exact ⟨d, k, m, x, hd, hk, hs, hm, hx, finds_time hs hx, rfl⟩

/-- **The votes behind an early confirmation are genuine.** -/
theorem quick_genuine (hc : Clean r) (c W η : Time) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) (v : V) (s : Nat) : ∀ w ∈ (quick r).all v s, w.votes.resolved ⊆ w.votes.all ∧
    ∀ x X, (x, X) ∈ w.votes.all → (x ∈ (run r c W η).voters s ∨ x ∈ (run r c W η).others s) ∧ (x ∈ (run r c W η).voters s → X = (run r c W η).vote s x) := by
  intro w hw
  refine ⟨quick_sub hw, fun x X hX => ?_⟩
  obtain ⟨d, k, m, z, -, hk, -, hm, -, ht, rfl⟩ := quick_facts hw
  obtain ⟨y, t, hy, -, hs, e⟩ := hX
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have h := held_genuine hc c W η hW hη (i := k + 1) hk ((show evtTime r k ≤ _ from ht.le).trans (time_le (by omega))) (.inl ⟨y, t, rfl, (check_in hc.exec hm).2.2.1 hy⟩) hs
  exact ⟨h.1, fun hx => congrArg (target r s) (h.2 hx).1.symm⟩

/-- **A node that stays awake still has the votes of its early confirmations.** -/
theorem quick_own (hc : Clean r) (c W η : Time) {v : V} {s d : Nat} (hu : v ∈ (run r c W η).up s d) : ∀ w ∈ quick r v s d, w.votes.all ⊆ (run r c W η).seen v s d := by
  intro w hw
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨k, hk, hs, m, hm, hd, x, hx, rfl⟩ := mem_quick.1 hw
  have hlt := finds_time hs hx
  suffices key : m.ac.heads ⊆ (EpbsRun.at r v (4 * s + d)).ac.heads from fun z ⟨y, t, hy, h⟩ => ⟨y, t, key hy, h⟩
  obtain ⟨⟨hh, haw⟩, hhor⟩ : v ∈ (epbsToday r c W η).up s d ∧ time r (4 * s + d) ≤ r.2.horizon := hu.resolve_right fun h => by omega
  have haw : ∀ u, time r (4 * s) ≤ u → u ≤ time r (4 * s + d) → r.1.awake v u = true := haw
  have hh : r.2.point.HonestAt v (time r (4 * s + d)) := hh
  have before_cut : ∀ {T l : Nat}, l < cut r T → l < r.2.events.length → evtTime r l ≤ time r T := fun {T l} h hl => by
    have he := List.getElem?_eq_getElem hl
    rw [evtTime_of_getElem he]
    exact ((lt_cut hv he).1 h).elim le_of_lt fun h => h.1.le
  have t1 : time r (4 * s + 1) = 4 * r.1.ΔAC * (s : Int) + r.1.ΔAC := by unfold time; push_cast; ring
  rcases hd with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  swap
  · rw [at_eq (by omega)]
    have hkc : k < cut r (4 * s + 2) := by
      have he := List.getElem?_eq_getElem hk
      exact (lt_cut hv he).2 (.inl (by rw [← evtTime_of_getElem he]; exact hlt))
    exact (check_kept hv hm hs haw hkc fun l h hl => before_cut h hl).2
  obtain ⟨-, hnr, hin, hstart, hkind⟩ := check_in hv hm
  rw [hs] at hstart hkind
  obtain ⟨j, e, ℓ, he, hl, ⟨hr, hnt⟩, hme⟩ := hkind.resolve_left hd
  have h0 : ∀ {l}, l < r.2.events.length → 0 ≤ evtTime r l := fun hl => (Family.cutTime_succ_mem hv hl).1
  have fine : ∀ {l}, l < r.2.events.length → Fine (sp := params r) (evtTime r l) (Reads.atCut r v l).node.ac (Reads.atCut r v l).node.fg := fun {l} hl => fine_atCut hv v l (h0 hl) fun _ hi _ => evtTime_mono hv hi.le hl
  by_cases hex : ∃ m, votingEarly r v s m
  · have hat : votingEarly r v s (EpbsRun.at r v (4 * s + 1)) := by
      have h : (4 * s + 1) % 4 = 1 ∧ ∃ m, votingEarly r v ((4 * s + 1) / 4) m := ⟨by omega, by rwa [show (4 * s + 1) / 4 = s by omega]⟩
      have e : EpbsRun.at r v (4 * s + 1) = h.2.choose := dite_eq_left h
      have := h.2.choose_spec
      rw [← e] at this
      rwa [show (4 * s + 1) / 4 = s by omega] at this
    obtain ⟨k', j', e', ℓ', he', hl', hlt', h1, h2, em⟩ := hat
    obtain ⟨ev', hev', hy'⟩ := log_event he'
    have hk' := (List.getElem?_eq_some_iff.1 hev').1
    have hnr' : ∀ u, r.2.events[k']? ≠ some (.restart v u) := by
      intro u hu
      have p := event_path hv v hu rfl
      rw [p.1] at he'
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? he')
      exact h1 (h2 ▸ rfl)
    have q' := event_steps hv v hnr'
    have hs' : (params r).slot (evtTime r k') = s := by
      have h := (q'.call_from he' hl').2.2
      rw [h2] at h
      exact_mod_cast (h.resolve_left (Ne.symm h1)).symm
    have em := congrArg (fun m : Moment r => m.ac.heads) em
    dsimp only at em
    rw [em]
    rcases lt_trichotomy k' k with hlk | rfl | hlk
    · have h3 := (q'.call_to (h0 hk') (fine hk') he' hl').2.2.1 (h2.trans (congrArg Int.ofNat hs'.symm))
      rw [show (clock ep (Model.pubOf r.1) (card_pos v)).slot (evtTime r k') = s from hs'] at h3
      exact absurd (hstart (voted_on hv (Nat.succ_le_of_lt hlk) h3 fun i a b => slot_between hv (i := k') (by omega) b.le hk hs' hs)) hd
    · have hme' := congrArg (fun m : Moment r => m.ac) hme
      dsimp only at hme'
      rw [hme'] at hd ⊢
      rcases lt_trichotomy j' j with hj | rfl | hj
      · refine absurd ?_ hd
        have h3 := (q'.call_next (h0 hk') (fine hk') he' hl' hj he hl).2 (h2.trans (congrArg Int.ofNat hs'.symm))
        exact h3.trans (congrArg Int.ofNat hs')
      · obtain rfl := Option.some.inj (he.symm.trans he')
        obtain rfl := Goldilocks.Cut.ac.inj (hl.symm.trans hl')
        exact fun _ h => h
      · exact (q'.call_next (h0 hk') (fine hk') he hl hj he' hl').1
    · have h3 := (check_kept hv hm hs haw hlk fun l h hl => (evtTime_mono hv h.le hk').trans hlt'.le).2
      exact fun x hx => (q'.adds_call (h0 hk') (fun h => h rfl) (fine hk') he' hl').2.1.1 x (h3 hx)
  · rw [show EpbsRun.at r v (4 * s + 1) = atTick r v (4 * s + 1) from dite_eq_right fun h => hex (by have := h.2; rwa [show (4 * s + 1) / 4 = s by omega] at this)]
    suffices hkc : k < cut r (4 * s + 1) from (check_kept hv hm hs haw hkc fun l h hl => before_cut h hl).2
    by_contra hkc
    obtain ⟨ev, hev, hy⟩ := log_event he
    have hp : ev.phase ≠ 0 := by
      cases ev with
      | restart w t => obtain rfl : w = v := hy; exact absurd hev (hnr t)
      | tick | deliver => nofun
    have ht : time r (4 * s + 1) ≤ evtTime r k := by
      rw [evtTime_of_getElem hev]
      exact not_lt.1 fun h => hkc ((lt_cut hv hev).2 (.inl h))
    have hj := (finds_some hx).1
    rw [hme] at hj hd
    exact hd (late_voted hv he hl hr hnt hs ht hj (haw _ (time_le (by omega)) le_rfl))

/-- **Votes have an order**: the events in which they are cast. -/
theorem quick_order (hc : Clean r) (c W η : Time) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) (s : Nat) : ∃ place : V → Nat, ∀ v ∈ (run r c W η).voters s, ∀ w ∈ quick r v s 1, ∀ x ∈ (run r c W η).voters s,
    (x, (run r c W η).vote s x) ∈ w.votes.all → place x < place v := by
  classical
  have hv := hc.exec
  let place : V → Nat := fun x => if h : ∃ k y, CastIn (sp := paramsOf r x) (eventLog r x k) (.head y) ∧ y.slot = s then h.choose else 0
  have at_place : ∀ {x k y}, CastIn (sp := paramsOf r x) (eventLog r x k) (.head y) → y.slot = s → place x = k := by
    intro x k y h hs
    have hex : ∃ k y, CastIn (sp := paramsOf r x) (eventLog r x k) (.head y) ∧ y.slot = s := ⟨k, y, h, hs⟩
    obtain ⟨y', h1, h2⟩ := hex.choose_spec
    exact (dite_eq_left hex).trans (one_head hv h1 h (h2.trans hs.symm)).1
  refine ⟨place, fun v hvo w hw x hx hX => ?_⟩
  obtain ⟨k, hk, hks, m, hm, hd, z, hz, rfl⟩ := mem_quick.1 hw
  have hd : m.ac.voted ≠ (s : Int) := hd.elim And.right fun h => absurd h.1 (by decide)
  obtain ⟨y, t, hy, -, hs, e⟩ := hX
  obtain ⟨rfl, -⟩ := Prod.mk.inj e
  obtain ⟨-, hnr, hin, hstart, hkind⟩ := check_in hv hm
  rw [hks] at hstart hkind
  have ht := finds_time hks hz
  obtain ⟨-, h2⟩ := held_genuine hc c W η hW hη (i := k + 1) hk ((show evtTime r k ≤ _ from ht.le).trans (time_le (by omega))) (.inl ⟨y, t, rfl, hin hy⟩) hs
  obtain ⟨-, kx, hkx, hcx⟩ := h2 hx
  obtain ⟨kv, yv, hcv, hsv⟩ := voter_cast hc c W η hW hvo
  rw [at_place hcx hs, at_place hcv hsv]
  -- the node has not voted before this event
  have slotv : (params r).slot (evtTime r kv) = s := ((event_casts hv v kv).own _ hcv).2.1.symm.trans hsv
  have hkv : k ≤ kv := by
    by_contra hlt
    have noted : (Reads.atCut r v (kv + 1)).node.ac.voted = (s : Int) := ((event_casts hv v kv).head.casts _ ⟨yv, rfl⟩ hcv).2.trans (congrArg Int.ofNat slotv)
    exact hd (hstart (voted_on hv (by omega) noted fun j a b => slot_between hv (i := kv) (by omega) (Nat.le_of_lt b) hk slotv hks))
  refine lt_of_le_of_ne (by omega) fun e => ?_
  obtain rfl : kx = k := by omega
  subst e
  -- then it is its own vote
  have hsame : r.2.key y.signer = v := by
    have h1 := (cast_event hv hcx).2.1
    have h2 := (cast_event hv hcv).2.1
    rcases h1 with h1 | ⟨_, h1⟩ <;> rcases h2 with h2 | ⟨_, h2⟩ <;> (have h3 := h1.symm.trans h2; injection h3 with h3; injection h3)
  obtain ⟨j, e, ℓ, he, hl, hr, rfl⟩ := hkind.resolve_left hd
  refine hd ((own_after hv he hl hr.1 hy ?_ (hs.trans hks.symm)).trans (congrArg Int.ofNat hs))
  rw [← hsame]
  exact (r.2.key.symm_apply_apply y.signer).symm

/-- info: 'Consensus.Layers.Slots.EpbsRun.quick_genuine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quick_genuine
/-- info: 'Consensus.Layers.Slots.EpbsRun.quick_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quick_own
/-- info: 'Consensus.Layers.Slots.EpbsRun.quick_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quick_order

end Consensus.Layers.Slots.EpbsRun
end
