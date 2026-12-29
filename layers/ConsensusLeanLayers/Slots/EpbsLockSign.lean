module
public import ConsensusLeanLayers.Slots.EpbsLockVote
import ConsensusLeanLayers.Slots.EpbsCounts
import ConsensusLeanLayers.Check.Move
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlotStartAttest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import Mathlib.Tactic.Ring

public section

/-! # The locks with which an ePBS node signs for finality

`locks_sign`: each lock that a node has when it signs, and that still binds, lies on a block that
the level locks for this node by then, or below one. A node signs in its tick. At the start of a
slot it has then no vote of the slot but its own. So if it signs with a block that it has just
confirmed, it is the whole committee (`Lone`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V] [Ordered r]
  {c W η : Time} {v : V} {s : Nat}

/-! ## What the level locks -/

/-- The locks of `stock` hold from 2 delays into a slot until 1 delay into the next. -/
theorem held_stock {t : Nat} (h1 : 4 * s + 2 ≤ t) (h2 : t ≤ 4 * s + 5) {X : Spot r} {N : Chain.Lock (Spot r)} (hN : N ∈ (first r c W η v s).all) (hX : X ≤ N.block) : (quick r).locked (paper r c W η) (run r c W η) v t X := by
  left
  change 2 ≤ t ∧ ∃ Y ∈ (paper r c W η).holds (run r c W η) v ((t - 2) / 4), X ≤ Y
  rw [show (t - 2) / 4 = s by omega]
  exact ⟨by omega, N.block, ⟨N, hN, rfl⟩, hX⟩

omit [DecidableEq V] [Nonempty V] [Fintype V] in
/-- Who holds a lock on a block holds one on each block below it. -/
theorem _root_.Consensus.Layers.Chain.Quick.locked_below {B : Type} [PartialOrder B] [OrderBot B] {q : Quick V B} {P : Parts V B} {R : Chain.Run V B} {v : V} {t : Nat} {T X : B} (hX : q.locked P R v t X) (h : T ≤ X) : q.locked P R v t T :=
  hX.imp (fun ⟨h1, Y, h2, h3⟩ => ⟨h1, Y, h2, h.trans h3⟩) fun ⟨h1, w, h2, h3⟩ => ⟨h1, w, h2, h.trans h3⟩

omit [DecidableEq V] [Nonempty V] [Fintype V] in
/-- And what it can sign with is good for each block below too. -/
theorem _root_.Consensus.Layers.Chain.Quick.signs_below {B : Type} [PartialOrder B] [OrderBot B] {q : Quick V B} {P : Parts V B} {R : Chain.Run V B} {v : V} {t : Nat} {T X : B} (hX : q.signs P R v t X) (h : T ≤ X) : q.signs P R v t T :=
  hX.imp (Quick.locked_below · h) fun ⟨h1, w, h2, h3⟩ => ⟨h1, w, h2, h.trans h3⟩

/-- An early confirmation holds 1 delay into its slot. -/
theorem held_write {X : Spot r} {w : Write V (Spot r)} (hw : w ∈ (quick r).all v (s + 1)) (hX : X ≤ w.block) : (quick r).locked (paper r c W η) (run r c W η) v (4 * s + 5) X := by
  right
  refine ⟨by omega, w, ?_, hX⟩
  rw [show (4 * s + 5 - 1) / 4 = s + 1 by omega]
  exact hw

omit [DecidableEq V] [Nonempty V] [Fintype V] in
theorem allowed_mem {B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {com : Nat → Set V} {e : Fresh B} {n : Nat} {w : Write V B} (ws : List (Write V B)) : ∀ S : Stock B, S.AllowsAll size com e n ws → w ∈ ws → ThreeQuarters size com n w.votes w.block := by
  induction ws with
  | nil => exact fun _ _ h => absurd h List.not_mem_nil
  | cons w' ws ih => exact fun S ⟨h1, h2⟩ hw => (List.mem_cons.1 hw).elim (fun e => e ▸ h1.2.1) (ih _ h2)

/-- **What a node holds within a slot**, up to its writes `w₁` and `w₂`. -/
theorem Prog.below {ms : List (Time × Moment r)} {w₁ w₂ : List (Write V (Spot r))} {m : Moment r} (P : Prog r c W η v s ms w₁ w₂ m) :
    (∀ w, w ∈ w₁ ∨ w ∈ w₂ → ThreeQuarters (fun _ A => A.ncard) (committee r c W η) (s + 1) w.votes w.block) ∧
      ∃ S, Tracks m s S ∧ ∀ M ∈ S.all, (∃ N ∈ (first r c W η v s).all, M.block ≤ N.block) ∨ ∃ w, (w ∈ w₁ ∨ w ∈ w₂) ∧ M.block ≤ w.block := by
  obtain ⟨⟨-, P1⟩, ⟨-, rfl, K⟩ | ⟨-, -, h3, K⟩⟩ := P
  · exact ⟨fun w hw => allowed_mem _ _ P1 (hw.resolve_right List.not_mem_nil), _, K, fun M hM => (writing_below _ _ M hM).imp id fun ⟨w, hw, h⟩ => ⟨w, .inl hw, h⟩⟩
  · refine ⟨fun w hw => hw.elim (allowed_mem _ _ P1) (allowed_mem _ _ h3), _, K, fun M hM => ?_⟩
    rcases writing_below _ _ M hM with ⟨N, hN, h⟩ | ⟨w, hw, h⟩
    · obtain ⟨N', hN', h'⟩ := voting_below _ N hN
      exact (writing_below _ _ N' hN').imp (fun ⟨K, hK, h''⟩ => ⟨K, hK, h.trans (h'.trans h'')⟩) fun ⟨w, hw, h''⟩ => ⟨w, .inl hw, h.trans (h'.trans h'')⟩
    · exact .inr ⟨w, .inr hw, h⟩

/-- **And at the count.** -/
theorem full_below : ∀ M ∈ (full r c W η v s).all, (∃ N ∈ (first r c W η v s).all, M.block ≤ N.block) ∨ ∃ w ∈ (quick r).all v (s + 1), M.block ≤ w.block := by
  classical
  have ready : ∀ N ∈ (writing r s (first r c W η v s) (quick r v (s + 1) 1)).all, (∃ N' ∈ (first r c W η v s).all, N.block ≤ N'.block) ∨ ∃ w ∈ (quick r).all v (s + 1), N.block ≤ w.block :=
    fun N hN => (writing_below _ _ N hN).imp id fun ⟨w, hw, h⟩ => ⟨w, List.mem_append_left _ hw, h⟩
  intro M hM
  rcases writing_below _ _ M hM with ⟨N, hN, h⟩ | ⟨w, hw, h⟩
  · by_cases hu : v ∈ (run r c W η).up s 5
    · have e : (quick r).after (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (run r c W η) v s (first r c W η v s) = voting r c W η v s (writing r s (first r c W η v s) (quick r v (s + 1) 1)) := ite_eq_left hu
      rw [e] at hN
      obtain ⟨N', hN', h'⟩ := voting_below _ N hN
      exact (ready N' hN').imp (fun ⟨K, hK, h''⟩ => ⟨K, hK, h.trans (h'.trans h'')⟩) fun ⟨w, hw, h''⟩ => ⟨w, hw, h.trans (h'.trans h'')⟩
    · have e : (quick r).after (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (run r c W η) v s (first r c W η v s) = writing r s (first r c W η v s) (quick r v (s + 1) 1) := ite_eq_right hu
      rw [e] at hN
      exact (ready N hN).imp (fun ⟨K, hK, h''⟩ => ⟨K, hK, h.trans h''⟩) fun ⟨w, hw, h''⟩ => ⟨w, hw, h.trans h''⟩
  · exact .inr ⟨w, List.mem_append_right _ hw, h⟩

/-! ## Early confirmations up to an event -/

theorem mem_done {d k : Nat} {w : Write V (Spot r)} : w ∈ done r v s d k ↔ ∃ l < k, (params r).slot (evtTime r l) = s ∧ ∃ m ∈ checks r v l, gives r s d (evtTime r l) m = some w := by
  unfold done
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_filterMap, decide_eq_true_eq]
  exact ⟨fun ⟨l, ⟨h1, h2⟩, h3⟩ => ⟨l, h1, h2, h3⟩, fun ⟨l, h1, h2, h3⟩ => ⟨l, ⟨h1, h2⟩, h3⟩⟩

/-- What `quick` lists comes from a check, with the votes that the node has then. -/
theorem gives_votes {d : Nat} {t : Time} {m : Moment r} {w : Write V (Spot r)} (h : gives r s d t m = some w) : w.votes.resolved ⊆ m.heads s := by
  classical
  unfold gives at h
  split at h
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact fun y hy => hy.1
  · cases h

omit [Ordered r] in
/-- What a node does at the start of a slot, it does in its tick. -/
theorem start_tick (hv : (epbsSystem ep V).Valid r) {k : Nat} (hk : r.2.events[k]? = some (Model.Event.tick v (time r (4 * (s + 1))))) {l : Nat} (hl : l ≤ k) (hs : (params r).slot (evtTime r l) = s + 1)
    {ev} (hev : r.2.events[l]? = some ev) (hy : ev.node = v) (hp : ev.phase ≠ 0) : l = k := by
  have e4 : time r (4 * (s + 1)) = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) := by unfold time; push_cast; ring
  by_contra hne
  have h1 := Family.events_before_slotStart r hv e4 hk l (lt_of_le_of_ne hl hne) ev hev hy hp
  rw [← evtTime_of_getElem hev] at h1
  exact absurd h1 (not_lt.2 ((ProtocolBlocks.ts_le_iff_le_slot (params r) (Family.cutTime_succ_mem hv (List.getElem?_eq_some_iff.1 hev).1).1 (s + 1 : Nat)).2 (Int.ofNat_le.2 hs.ge)))

variable (r c W η) in
/-- **Node `v` alone confirms a block at or above `X` at the start of slot `s + 1`**, in its tick `k`. It is the whole committee, and has just voted. -/
structure Lone (v : V) (s k : Nat) (X : Spot r) : Prop where
  all : committee r c W η (s + 1) = {v}
  casts : ∃ y, CastIn (sp := paramsOf r v) (eventLog r v k) (.head y) ∧ y.slot = s + 1
  wrote : ∃ w ∈ (quick r).all v (s + 1), X ≤ w.block

theorem Lone.below {k : Nat} {T X : Spot r} (L : Lone r c W η v s k X) (h : T ≤ X) : Lone r c W η v s k T :=
  { L with wrote := let ⟨w, h1, h2⟩ := L.wrote; ⟨w, h1, h.trans h2⟩ }

/-- The lock holds 1 delay later. -/
theorem Lone.held {k : Nat} {X : Spot r} (L : Lone r c W η v s k X) : (quick r).locked (paper r c W η) (run r c W η) v (4 * s + 5) X :=
  let ⟨_, h1, h2⟩ := L.wrote; held_write h1 h2

/-- **Who confirms a block at the start of a slot is the whole committee**: before anything reaches the node, it has only its own vote of the slot. -/
theorem lone_start (hc : Faithful r) {k : Nat} (hk : r.2.events[k]? = some (Model.Event.tick v (time r (4 * (s + 1))))) {l : Nat} (hl : l ≤ k) (hs : (params r).slot (evtTime r l) = s + 1) {m : Moment r} (hm : m ∈ checks r v l) {w : Write V (Spot r)}
    (hw : w.votes.resolved ⊆ m.heads (s + 1)) (h3 : ThreeQuarters (fun _ A => A.ncard) (committee r c W η) (s + 1) w.votes w.block) :
    committee r c W η (s + 1) = {v} ∧ ∃ y, CastIn (sp := paramsOf r v) (eventLog r v k) (.head y) ∧ y.slot = s + 1 := by
  have hv := hc.exec
  have e4 : time r (4 * (s + 1)) = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) := by unfold time; push_cast; ring
  have hkl := (List.getElem?_eq_some_iff.1 hk).1
  obtain ⟨j, e, ℓ, he, -⟩ := mem_checks.1 hm
  obtain ⟨ev, hev, hy⟩ := log_event he
  have hp : ev.phase ≠ 0 := by
    cases ev with
    | restart w t => obtain rfl : w = v := hy; exact ((check_in hv hm).2.1 t hev).elim
    | _ => nofun
  obtain rfl := start_tick hv hk hl hs hev hy hp
  have htk : evtTime r l = time r (4 * (s + 1)) := evtTime_of_getElem hk
  have hh : r.2.point.HonestAt v (evtTime r l) := by rw [htk]; exact (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? hk)
  have own : ∀ z ∈ backers w.votes w.block, z = v ∧ ∃ y u, (y, u) ∈ (Reads.atCut r v (l + 1)).node.ac.heads ∧ y.slot = s + 1 ∧ r.2.key y.signer = v := by
    rintro z ⟨Y, hY, -⟩
    obtain ⟨y, u, hy, -, hys, e⟩ := hw hY
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    have h1 := (check_in hv hm).2.2.1 hy
    have h2 := slotStart_pool_own hv (s := s) (by rw [← e4]; exact hk) hh h1 hys.ge
    exact ⟨h2, y, u, h1, hys, h2⟩
  have h1 := Set.ncard_le_ncard (show backers w.votes w.block ∩ committee r c W η (s + 1) ⊆ {v} from fun z hz => (own z hz.1).1) (Set.toFinite _)
  rw [Set.ncard_singleton] at h1
  unfold ThreeQuarters at h3
  dsimp only at h3
  have h4 : 0 < (committee r c W η (s + 1)).ncard := by rw [committee_card hv]; exact seats_pos
  obtain ⟨z, hz, hzc⟩ := Set.nonempty_of_ncard_ne_zero (show (backers w.votes w.block ∩ committee r c W η (s + 1)).ncard ≠ 0 by omega)
  obtain ⟨rfl, y, u, hy', hys, hyv⟩ := own z hz
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 (show (committee r c W η (s + 1)).ncard = 1 by omega)
  refine ⟨by rw [hx] at hzc ⊢; rw [Set.mem_singleton_iff.1 hzc], y, ?_, hys⟩
  obtain ⟨k', hk', hcast⟩ := held_cast hv hkl (m := .head y) (.inl ⟨y, u, rfl, hy'⟩) (congrArg some (by rw [← hyv]; exact (r.2.key.symm_apply_apply y.signer).symm)) hh
  obtain ⟨-, hsend, -⟩ := cast_event hv hcast
  have hsk : (params r).slot (evtTime r k') = s + 1 := ((event_casts hv z k').own _ hcast).2.1.symm.trans hys
  obtain rfl : k' = l := by
    rcases hsend with h | ⟨_, h⟩ <;> exact start_tick hv hk (Nat.lt_succ_iff.1 hk') hsk h rfl nofun
  exact hcast

/-! ## After the count -/

omit [Fintype V] [DecidableEq V] [Nonempty V] in
/-- A fast lock written at a count binds in the next slot too. -/
theorem fast_lasts {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time} {n : Nat} (ht : sp.slot t = n + 1) : n + 2 ≤ AC.fastExpiry sp A Φ t n := by
  classical
  unfold AC.fastExpiry
  dsimp only
  have := sp.two_le_k
  have := sp.two_le_c
  refine le_min (by omega) ?_
  rcases hm : (((AC.live sp A Φ t).filter fun l => l.fast && l.slot < n).map EpbsGoldilocks.Lock.expiry).max? with _ | e
  · rw [hm]
    change _ ≤ n + sp.c
    omega
  · rw [hm]
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 (List.max?_eq_some_iff.1 hm).1
    obtain ⟨L₀, -, h1, -, -, -, h2, -⟩ := AC.mem_live (List.mem_filter.1 hL).1
    change _ ≤ L.expiry + sp.c
    have := h1.trans h2.ge
    omega

/-- **The locks right after the count**, in slot `s + 1`: each lies below one that the level holds then. -/
theorem counted_held (hc : Faithful r) {i : Nat} (hi : r.2.events[i]? = some (Model.Event.tick v (time r (4 * s + 6)))) (x₀)
    {L : EpbsGoldilocks.Lock} (hL : L ∈ (AC.tick (params r) (withInput (Reads.atCut r v i).node x₀).ac (Reads.atCut r v i).node.fg.toFrame (time r (4 * s + 6)) (r.2.ownKey v)).1.locks) (hx : s + 1 ≤ L.expiry)
    {X : Spot r} (hX : node Slots.Name.root X = L.target) (hr : (atTick r v (4 * s + 6)).root ≤ X) :
    (∃ M ∈ (full r c W η v s).all, X ≤ M.block) ∨ ∃ N ∈ (first r c W η v (s + 1)).all, X ≤ N.block := by
  classical
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hs, e6⟩ := slot_count (r := r) s
  have hh : r.2.point.HonestAt v (time r (4 * s + 6)) := (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? hi)
  rw [atTick_eq hv hi] at hL
  set m := atTick r v (4 * s + 6) with hm
  have g : Good (time r (4 * s + 6)) m := good_atTick hv hh
  have K : Tracks m s (full r c W η v s) := locks_count hc c W η v s
  have old : ∀ {L : EpbsGoldilocks.Lock}, L ∈ m.ac.locks → s + 1 ≤ L.expiry → ∀ {X : Spot r}, node Slots.Name.root X = L.target → m.root ≤ X → ∃ M ∈ (full r c W η v s).all, X ≤ M.block := fun {L} hL hx {X} hX hr => by
    obtain ⟨M, hM, e, -⟩ := K.1.here L hL hx X hX hr
    exact ⟨M, part_all.2 ⟨_, hM⟩, e.ge⟩
  change L ∈ (AC.tick (params r) { m.ac with input := x₀ } m.fg.toFrame (time r (4 * s + 6)) (r.2.ownKey v)).1.locks at hL
  obtain ⟨tl1, tl2⟩ := tick_locks (sp := params r) { m.ac with input := x₀ } m.fg.toFrame (r.2.ownKey v) hΔ e6 (by rw [hs]; omega)
  rw [hs, Nat.add_sub_cancel] at tl1
  by_cases hj : AC.joined (params r) { m.ac with input := x₀ } (time r (4 * s + 6))
  swap
  · rw [tl2 hj] at hL
    exact .inl (old hL hx hX hr)
  rw [tl1 hj] at hL
  rcases hres : Confirmation.getConfirmation m.fg.toFrame s (EpbsRules.counts (params r) { m.ac with input := x₀ } m.fg.toFrame s) with _ | x
  · rw [regular_none (sp := params r) hres] at hL
    exact .inl (old hL hx hX hr)
  by_cases hlast : s + 2 ≤ L.expiry
  · -- the level writes it too, and it lasts
    have haw := joined_awake hv (v := v) (k := i) (.inl (by rw [show evtTime r i = _ from evtTime_of_getElem hi]; exact hi)) (by
      rw [show evtTime r i = _ from evtTime_of_getElem hi, atTick_eq hv hi]; exact hj)
    rw [show evtTime r i = time r (4 * s + 6) from evtTime_of_getElem hi, show (paramsOf r v).slot (time r (4 * s + 6)) = s + 1 from hs, Nat.add_sub_cancel] at haw
    have hu : v ∈ (run r c W η).awake s := .inl ⟨⟨hh, haw⟩, by
      have := (Family.cutTime_succ_mem hv (List.getElem?_eq_some_iff.1 hi).1).2
      rwa [show r.2.cutTime (i + 1) = _ from evtTime_of_getElem hi] at this⟩
    obtain ⟨M, hM, e, h1, -⟩ := (count_state hc c W η hu x₀).1.1.here L hL hx X hX hr
    have hM' : M ∈ (after r c W η v s).older ∨ M ∈ (after r c W η v s).recent := by
      rcases part_all.2 ⟨_, hM⟩ with (h | h) | h
      · exact .inl h
      · exact .inr h
      · exact (Set.notMem_empty _ h).elim
    refine .inr ⟨M, ?_, e.ge⟩
    have h2 : s + 2 ≤ M.last := h1.symm ▸ hlast
    exact .inl (hM'.imp (fun h => ⟨h, h2⟩) fun h => ⟨h, h2⟩)
  · -- it ends in this slot, so it is an old one
    rw [regular_new (sp := params r) hres] at hL
    have hk := (params r).two_le_k
    rcases List.mem_append.1 hL with hL | hL
    · exfalso
      rcases List.mem_append.1 hL with hL | hL
      · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hL)
        exact hlast (fast_lasts hs)
      · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hL)
        exact hlast (by change s + 2 ≤ s + (params r).k; omega)
    · have S : Sees Slots.Name.root slot ({ m.ac with input := x₀ } : State (Fintype.card V)).holds ({ m.ac with input := x₀ } : State (Fintype.card V)).sampled m.fg.toFrame (m.known.limits (record r)) := g.sees hc
      obtain ⟨L₀, hL₀, h1, X₀, Y, -, eX₀, hY, rfl⟩ := (live_iff (sp := params r) S).1 hL
      obtain rfl : X = Y := S.node_inj hX
      rw [hs] at h1
      obtain ⟨M, hM, h2⟩ := old hL₀ h1 eX₀ (hr.trans hY.1.2)
      exact .inl ⟨M, hM, hY.1.2.trans h2⟩

/-! ## The signature -/

/-- **A node signs with locks that the level holds then**, or did up to 2 delays before, or it is the whole committee and signs with what it has just confirmed. -/
theorem locks_sign (hc : Faithful r) (c W η : Time) {k j n : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hcall : ℓ.call = .toFG) (hn : evtTime r k = time r n)
    {L : EpbsGoldilocks.Lock} (hL : L ∈ (e.acPre : State (Fintype.card V)).locks) (hx : (params r).slot (evtTime r k) ≤ L.expiry) {X : Spot r} (hX : node Slots.Name.root X = L.target) (hr : (before r v k j).root ≤ X) :
    (∃ t' ≤ n, n ≤ t' + 2 ∧ (quick r).locked (paper r c W η) (run r c W η) v t' X) ∨ ∃ s, n = 4 * (s + 1) ∧ Lone r c W η v s k X := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hne : ℓ.call ≠ .restart := by rw [hcall]; exact nofun
  obtain ⟨hk, -, -⟩ := call_node hv he hl hne
  obtain ⟨-, -, -, -, h0, hh⟩ := call_event hv he
  obtain ⟨htick, -⟩ := toFG_call_tick he hl hcall
  have hroot : ∀ {k'}, k' ≤ k → (cutAt r v k').root ≤ X := fun {k'} h => (cut_later hc v h).2.trans (((before_later hc hk hh (Nat.zero_le j)).2 : (cutAt r v k).root ≤ _).trans hr)
  -- times and steps
  have steps : ∀ {a}, time r a ≤ evtTime r k → a ≤ n := fun {a} h => by
    by_contra h'
    rw [hn] at h
    exact absurd h (not_le.2 (mul_lt_mul_of_pos_right (by exact_mod_cast not_le.1 h') hΔ))
  have steps' : ∀ {a : Nat}, evtTime r k < time r a → n < a := fun {a} h => by
    rw [hn] at h
    exact_mod_cast lt_of_mul_lt_mul_right h hΔ.le
  have ts : ∀ {a : Nat}, a ≤ (params r).slot (evtTime r k) → time r (4 * a) ≤ evtTime r k := fun {a} h => by
    refine le_of_eq_of_le ?_ ((ProtocolBlocks.ts_le_iff_le_slot (params r) h0 (a : Nat)).2 (Int.ofNat_le.2 h))
    change ((4 * a : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((a : Nat) : Int)
    push_cast; ring
  have ts' : ∀ {a : Nat}, (params r).slot (evtTime r k) < a → evtTime r k < time r (4 * a) := fun {a} h => by
    refine lt_of_lt_of_eq (not_le.1 fun h' => absurd ((ProtocolBlocks.ts_le_iff_le_slot (params r) h0 (a : Nat)).1 h') (not_le.2 (Int.ofNat_lt.2 h))) ?_
    change 4 * r.1.ΔAC * ((a : Nat) : Int) = ((4 * a : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  have cutlt : ∀ {a}, evtTime r k < time r a → k < cut r a := fun h => (lt_cut hv htick).2 (.inl h)
  have cutle : ∀ {a}, time r a ≤ evtTime r k → cut r a ≤ k := fun h => not_lt.1 fun h' => absurd ((event_between (T := 0) hv htick Nat.one_ne_zero).2 h') (not_lt.2 h)
  rcases hslot : (params r).slot (evtTime r k) with _ | s
  · -- in slot 0 there is no lock
    have hk1 : k < cut r (4 * (0 + 1)) := cutlt (ts' (by omega))
    rw [(start_late hc v hk1 (locks_start hc v k hk1.le)).2 j e he] at hL
    exact absurd hL List.not_mem_nil
  rw [hslot] at hx
  have h4 : time r (4 * (s + 1)) ≤ evtTime r k := ts hslot.ge
  have hn4 : 4 * (s + 1) ≤ n := steps h4
  have h8 : k < cut r (4 * (s + 1 + 1)) := cutlt (ts' (by omega))
  have hn8 : n < 4 * (s + 1 + 1) := steps' (ts' (by omega))
  rcases lt_or_ge (evtTime r k) (time r (4 * s + 6)) with hlt | hge
  · -- before the count
    have hk1 := cutle h4
    have hk2 := cutlt hlt
    have hn6 := steps' hlt
    have P := (((begins hc c W η v s).cuts hc hk1 hk2.le).event hc fun _ _ _ _ => ⟨hslot, hlt⟩).2 j e he
    obtain ⟨three, S, K, hS⟩ := P.below
    obtain ⟨M, hM, e1, -⟩ := K.1.here L hL hx X hX hr
    rcases hS M (part_all.2 ⟨_, hM⟩) with ⟨N, hN, h⟩ | ⟨w, hw, h⟩
    · exact .inl ⟨4 * s + 4, by omega, by omega, held_stock (by omega) (by omega) hN (e1.ge.trans h)⟩
    -- where this early confirmation comes from
    have hsub : ∀ m ∈ (List.range j).flatMap (atCall r v k), m ∈ checks r v k := fun m hm => by
      obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 hm
      rw [checks_eq]
      exact List.mem_flatMap.2 ⟨i, List.mem_range.2 ((List.mem_range.1 hi).trans (List.getElem?_eq_some_iff.1 he).1), hm⟩
    have src : ∀ d, w ∈ done r v (s + 1) d k ++ ((List.range j).flatMap (atCall r v k)).filterMap (gives r (s + 1) d (evtTime r k)) → ∃ l ≤ k, (params r).slot (evtTime r l) = s + 1 ∧ ∃ m ∈ checks r v l, gives r (s + 1) d (evtTime r l) m = some w := fun d hw => by
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨l, h1, h2⟩ := mem_done.1 hw
        exact ⟨l, h1.le, h2⟩
      · obtain ⟨m, hm, h⟩ := List.mem_filterMap.1 hw
        exact ⟨k, le_rfl, hslot, m, hsub m hm, h⟩
    obtain ⟨d, hd, l, hl', hsl, m, hm, hg⟩ : ∃ d, (d = 1 ∨ d = 2) ∧ ∃ l ≤ k, (params r).slot (evtTime r l) = s + 1 ∧ ∃ m ∈ checks r v l, gives r (s + 1) d (evtTime r l) m = some w :=
      hw.elim (fun h => ⟨1, .inl rfl, src 1 h⟩) fun h => ⟨2, .inr rfl, src 2 h⟩
    have hq' : w ∈ quick r v (s + 1) d := mem_done.2 ⟨l, hl'.trans_lt hk, hsl, m, hm, hg⟩
    have hq : w ∈ (quick r).all v (s + 1) := by
      rcases hd with rfl | rfl
      · exact List.mem_append_left _ hq'
      · exact List.mem_append_right _ hq'
    by_cases h5 : 4 * s + 5 ≤ n
    · exact .inl ⟨4 * s + 5, h5, by omega, held_write hq (e1.ge.trans h)⟩
    · -- it signs right at the start of the slot
      have hn' : n = 4 * (s + 1) := by omega
      rw [hn, hn'] at htick
      obtain ⟨h6, h7⟩ := lone_start hc htick hl' hsl hm (gives_votes hg) (three w hw)
      exact .inr ⟨s, hn', h6, h7, w, hq, e1.ge.trans h⟩
  · -- after the count
    left
    have hn6 : 4 * s + 6 ≤ n := steps hge
    have hk6 := cutle hge
    have done' : (∃ M ∈ (full r c W η v s).all, X ≤ M.block) ∨ (∃ N ∈ (first r c W η v (s + 1)).all, X ≤ N.block) → ∃ t' ≤ n, n ≤ t' + 2 ∧ (quick r).locked (paper r c W η) (run r c W η) v t' X := by
      rintro (⟨M, hM, h⟩ | ⟨N, hN, h⟩)
      · rcases full_below M hM with ⟨N, hN, h'⟩ | ⟨w, hw, h'⟩
        · exact ⟨4 * s + 5, by omega, by omega, held_stock (by omega) (by omega) hN (h.trans h')⟩
        · exact ⟨4 * s + 5, by omega, by omega, held_write hw (h.trans h')⟩
      · exact ⟨4 * s + 6, hn6, by omega, held_stock (by omega) (by omega) hN h⟩
    have r6 : (atTick r v (4 * s + 6)).root ≤ X := hroot hk6
    by_cases ht : ∃ i : Nat, r.2.events[i]? = some (Model.Event.tick v (time r (4 * s + 6)))
    swap
    · have no : ∀ l : Nat, r.2.events[l]? ≠ some (Model.Event.tick v (time r (4 * s + 6))) := fun l h => ht ⟨l, h⟩
      rw [(locks_late hc v hk6 h8 (no k)).2 j e he, locks_until hc v le_rfl (fun l _ => no l) k hk6 h8.le] at hL
      obtain ⟨M, hM, e1, -⟩ := (locks_count hc c W η v s).1.here L hL hx X hX r6
      exact done' (.inl ⟨M, part_all.2 ⟨_, hM⟩, e1.ge⟩)
    obtain ⟨i, hi⟩ := ht
    have hil := (List.getElem?_eq_some_iff.1 hi).1
    have hti : evtTime r i = time r (4 * s + 6) := evtTime_of_getElem hi
    have hci : cut r (4 * s + 6) ≤ i := not_lt.1 fun h => ((lt_cut hv hi).1 h).elim (lt_irrefl _) fun h => absurd h.2 Nat.one_ne_zero
    have one : ∀ l : Nat, r.2.events[l]? = some (Model.Event.tick v (time r (4 * s + 6))) → l = i := fun l h =>
      (List.Nodup.getElem_inj_iff (show r.2.ExecutionValid from hv).toStructuralValid.nodup (hi := (List.getElem?_eq_some_iff.1 h).1) (hj := hil)).1 (by rw [(List.getElem?_eq_some_iff.1 hi).2, (List.getElem?_eq_some_iff.1 h).2])
    have hik : i ≤ k := by
      by_contra h
      have h1 := evtTime_mono hv (not_le.1 h).le hil
      rw [hti] at h1
      have h2 := one k (by rw [← le_antisymm h1 hge]; exact htick)
      omega
    obtain ⟨x₀, c1, c2⟩ := count_call hc hi
    refine done' (counted_held hc hi x₀ ?_ hx hX r6)
    rcases hik.eq_or_lt with rfl | hik
    · rcases j with _ | j
      · obtain ⟨y, ℓ', e0, -⟩ := event_path hv v hi rfl
        rw [e0] at he
        obtain rfl := Option.some.inj he
        obtain rfl := Goldilocks.Cut.ac.inj hl
        cases hcall
      · rw [← c2 j e he]; exact hL
    · have only : ∀ l : Nat, i + 1 ≤ l → r.2.events[l]? ≠ some (Model.Event.tick v (time r (4 * s + 6))) := fun l hl h => by have := one l h; omega
      rw [(locks_late hc v hk6 h8 (only k hik)).2 j e he, locks_until hc v (hci.trans (Nat.le_succ i)) only k hik h8.le, c1] at hL
      exact hL

/-- Either way the level allows it to sign. -/
theorem signs_of {k n : Nat} {X : Spot r} (h : (∃ t' ≤ n, n ≤ t' + 2 ∧ (quick r).locked (paper r c W η) (run r c W η) v t' X) ∨ ∃ s, n = 4 * (s + 1) ∧ Lone r c W η v s k X) :
    ∃ t' ≤ n, n ≤ t' + 2 ∧ (quick r).signs (paper r c W η) (run r c W η) v t' X := by
  rcases h with ⟨t', h1, h1', h2⟩ | ⟨s, rfl, L⟩
  · exact ⟨t', h1, h1', .inl h2⟩
  · refine ⟨_, le_rfl, by omega, .inr ⟨by omega, ?_⟩⟩
    rw [Nat.mul_div_cancel_left _ (by decide)]
    exact L.wrote

/-- info: 'Consensus.Layers.Slots.EpbsRun.locks_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locks_sign

end Consensus.Layers.Slots.EpbsRun
end
