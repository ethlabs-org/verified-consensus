module
public import ConsensusLeanLayers.Combined.TodayEpbsOutput
public import ConsensusLeanLayers.Slots.EpbsClock
public import ConsensusLeanLayers.Slots.EpbsRecord
import ConsensusLeanLayers.Slots.EpbsWrites
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Check.QuickChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Today's ePBS nodes at every moment of a run

`moments` reads off what a node is like after each event, in the words of `Optimistic/Moments`. A
number past the last event counts as the end of the run. `moments_fit` says that this fits what the
run of the level says at full delays, whatever the network does. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules
open Optimistic (Moments)

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V] [Ordered r]

variable (r) in
/-- **The moments of the run**, one after each number of events. -/
@[expose] noncomputable def moments : Moments V (Spot r) Nat where
  time := step r
  known v i := (cutAt r v i).known
  votes v i := (cutAt r v i).heads (slotAt (step r i))
  voted v i := (cutAt r v i).ac.voted = ((step r i / 4 : Nat) : Int)
  since v i := (done r v (step r i / 4) (if (cutAt r v i).ac.voted = ((step r i / 4 : Nat) : Int) then 2 else 1) i).length
  asked := (display r).reads

/-! ## Early confirmations so far -/

theorem mem_done {v : V} {s d i : Nat} {w : Write V (Spot r)} : w ∈ done r v s d i ↔ ∃ k < i, (params r).slot (evtTime r k) = s ∧ ∃ m ∈ checks r v k, gives r s d (evtTime r k) m = some w := by
  unfold done
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_filterMap, decide_eq_true_eq, and_assoc]

theorem done_prefix (v : V) (s d : Nat) {i j : Nat} (h : i ≤ j) : done r v s d i <+: done r v s d j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold done
  rw [List.range_add, List.filter_append, List.flatMap_append]
  exact List.prefix_append _ _

/-- If later checks give nothing, nothing more comes. -/
theorem done_still (v : V) (s d : Nat) {i j : Nat} (hi : i ≤ j) (h : ∀ k, i ≤ k → k < j → (params r).slot (evtTime r k) = s → ∀ m ∈ checks r v k, gives r s d (evtTime r k) m = none) : done r v s d j = done r v s d i := by
  induction j, hi using Nat.le_induction with
  | base => rfl
  | succ j hi ih =>
    rw [← ih fun k a b => h k a (b.trans (Nat.lt_succ_self j))]
    unfold done
    rw [List.range_succ, List.filter_append, List.flatMap_append]
    refine (congrArg _ (List.flatMap_eq_nil_iff.2 fun k hk => ?_)).trans (List.append_nil _)
    obtain ⟨hk, hs⟩ := List.mem_filter.1 hk
    obtain rfl := List.mem_singleton.1 hk
    exact List.filterMap_eq_nil_iff.2 fun m hm => h k hi (Nat.lt_succ_self k) (of_decide_eq_true hs) m hm

theorem done_end (hv : (epbsSystem ep V).Valid r) (v : V) (s d : Nat) {i : Nat} (hi : r.2.events.length ≤ i) : done r v s d i = quick r v s d :=
  done_still v s d hi fun _ a _ _ _ hm => absurd (check_in hv hm).1 (not_lt.2 a)

theorem done_quick (hv : (epbsSystem ep V).Valid r) (v : V) (s d i : Nat) : done r v s d i <+: quick r v s d := by
  rw [← done_end hv v s d (le_max_right i _)]
  exact done_prefix v s d (le_max_left i _)

/-- **Once a node has voted** it confirms nothing more as before the vote. -/
theorem done_voted (hv : (epbsSystem ep V).Valid r) {v : V} {i s : Nat} (hi : i ≤ r.2.events.length) (hs : step r i / 4 = s) (h : (cutAt r v i).ac.voted = (s : Int)) : done r v s 1 i = quick r v s 1 := by
  rw [← done_end hv v s 1 le_rfl]
  refine (done_still v s 1 hi fun k h1 h2 h3 m hm => ?_).symm
  have h4 : (Reads.atCut r v k).node.ac.voted = (s : Int) := by
    refine voted_on hv h1 h fun j a b => le_antisymm ?_ ?_
    · rw [← h3]
      exact ProtocolBlocks.slot_mono (params r) (Family.cutTime_succ_mem hv (b.trans h2)).1 (evtTime_mono hv b.le h2)
    · rw [← hs, ← slot_step hv hi]
      exact ProtocolBlocks.slot_mono (params r) (cutTime_pos hv hi) ((event_side hv hi (b.trans h2)).2 a)
  have h5 := (check_in hv hm).2.2.2.1
  rw [h3] at h5
  unfold gives
  exact ite_eq_right fun h6 => h6.elim (fun h6 => h6.2 (h5 h4)) fun h6 => absurd h6.1 (by decide)

/-- **Before its vote** it has confirmed nothing as after it. -/
theorem done_fresh (hc : Faithful r) {v : V} {i s : Nat} (hi : i ≤ r.2.events.length) (hs : step r i / 4 = s) (h : (cutAt r v i).ac.voted ≠ (s : Int)) : done r v s 2 i = [] := by
  have hv := hc.exec
  rcases s with _ | s
  · exact List.prefix_nil.1 (quick_start (r := r) v 2 ▸ done_quick hv v 0 2 i)
  have P := begins hc 0 0 0 v s
  have hab : cut r (4 * (s + 1)) ≤ cut r (4 * s + 6) := cut_le (time_mono (by omega))
  rcases le_total i (cut r (4 * s + 6)) with h1 | h1
  · rcases le_total (cut r (4 * (s + 1))) i with h2 | h2
    · exact (P.cuts hc h2 h1).2.elim (·.2.1) fun h3 => absurd h3.1 h
    · have h3 := (P.cuts hc le_rfl hab).2.elim (·.2.1) fun h3 => absurd h3.1 (voted_before hv v (s + 1) _ le_rfl).ne
      exact List.prefix_nil.1 (h3 ▸ done_prefix v (s + 1) 2 h2)
  · have h3 := (P.cuts hc hab le_rfl).2.elim (·.2.1) fun h3 => absurd (voted_on hv h1 h3.1 fun k a b => ?_) h
    · rw [done_all hc] at h3
      exact List.prefix_nil.1 (h3 ▸ done_quick hv v (s + 1) 2 i)
    · have hk := b.trans_le hi
      have he := List.getElem?_eq_getElem hk
      have h4 : time r (4 * s + 6) ≤ evtTime r k := by
        rw [evtTime_of_getElem he]
        exact not_lt.1 fun h => absurd ((lt_cut hv he).2 (.inl h)) (not_lt.2 a)
      exact slot_at ((time_mono (by omega)).trans h4) (((event_side hv hi hk).1 b).trans_lt ((step_time hv hi).2.trans_le (time_mono (by omega))))

omit [DecidableEq V] [Ordered r] [Nonempty V] [Fintype V] in
private theorem writes_congr {B T : Type} [PartialOrder B] [OrderBot B] {M : Moments V B T} {q : Chain.Quick V B} {v : V} {m m' : T} (h1 : M.time m = M.time m') (h2 : M.voted v m = M.voted v m') (h3 : M.since v m = M.since v m') : M.writes q v m = M.writes q v m' := by
  unfold Moments.writes
  dsimp only
  rw [h1, h3]
  by_cases h : M.voted v m
  · rw [ite_eq_left h, ite_eq_left (h2 ▸ h)]
  · rw [ite_eq_right h, ite_eq_right (h2 ▸ h)]

/-- **What it has confirmed early so far**, in the words of the level. -/
theorem writes_is (hc : Faithful r) (v : V) {i s : Nat} (hi : i ≤ r.2.events.length) (hs : step r i / 4 = s) : (moments r).writes (quick r) v i = done r v s 1 i ++ done r v s 2 i := by
  classical
  have hv := hc.exec
  subst hs
  unfold Moments.writes
  dsimp only
  rw [show (moments r).time i = step r i from rfl]
  by_cases h : (cutAt r v i).ac.voted = ((step r i / 4 : Nat) : Int)
  · have e : (moments r).since v i = (done r v (step r i / 4) 2 i).length := by
      change (done r v _ (if _ then 2 else 1) i).length = _
      rw [ite_eq_left h]
    rw [ite_eq_left (show (moments r).voted v i from h), e, ← done_voted hv hi rfl h]
    exact congrArg _ (List.prefix_iff_eq_take.1 (done_quick hv v _ 2 i)).symm
  · have e : (moments r).since v i = (done r v (step r i / 4) 1 i).length := by
      change (done r v _ (if _ then 2 else 1) i).length = _
      rw [ite_eq_right h]
    rw [ite_eq_right (show ¬ (moments r).voted v i from h), e, done_fresh hc hi rfl h, List.append_nil]
    exact (List.prefix_iff_eq_take.1 (done_quick hv v _ 1 i)).symm

/-! ## What a node knows -/

section
variable {c W η : Time} {f : Finality.Record V (Spot r)} {H : Set V} (R : TodayEpbsQuick.Runs ep.k ep.c (committee r c W η) slot Slots.Name.root (run r c W η) (mail r) f justified (knows r) H (quick r))
include R

/-- **It has what it confirmed early.** -/
theorem done_has (hc : Faithful r) {v : V} {s d i : Nat} {w : Write V (Spot r)} (hw : w ∈ done r v s d i) : w.block ∈ (cutAt r v i).has := by
  obtain ⟨k, hk, hs, m, hm, h⟩ := mem_done.1 hw
  have hq : w ∈ (quick r).all v s := by
    have := (done_quick hc.exec v s d i).subset hw
    unfold gives at h
    split_ifs at h with hd
    rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [List.mem_append_left _ this, List.mem_append_right _ this]
  unfold gives at h
  split_ifs at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  rcases s with _ | s
  · obtain ⟨d, -, h⟩ := mem_all hq
    rw [quick_start] at h
    cases h
  have h3 := (Optimistic.quick_allowed R.quick.toAllowed _ hq).2
  obtain ⟨u, Y, hY, hLY⟩ : (Chain.backers (write m (s + 1) d x).votes (write m (s + 1) d x).block).Nonempty := by
    by_contra hn
    unfold ThreeQuarters at h3
    rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.empty_inter] at h3
    have h4 : 3 * (committee r c W η (s + 1)).ncard ≤ 4 * (∅ : Set V).ncard := h3
    rw [Set.ncard_empty, committee_card hc.exec c W η (s + 1)] at h4
    have : 0 < (params r).committeeSize := seats_pos
    omega
  obtain ⟨j, e, ℓ, C⟩ := check_at hc hm
  exact (C.upto hc hk).1 (has_below hc C.good hY.2.1 hLY)
end

omit [Ordered r] in
private theorem root_in {t : Time} {m : Moment r} (g : Good t m) : m.fg.F ∈ m.fg.tree := (Goldilocks.Store.cache_invariants _ _ _ _ g.fine.reach).1

private theorem slotAt_step (T : Nat) : T + 1 ≤ 4 * slotAt T + 6 ∧ (2 ≤ T → 4 * slotAt T + 2 ≤ T) ∧ 4 * slotAt T ≤ T := by unfold slotAt; omega

/-- **What a node knows fits what it knows at full delays**, also in a record with other votes. -/
theorem knows_fit (hc : Faithful r) (ho : (honest r).Nonempty) (c W η : Time) {L F : Spot r → Set (V × Nat × Spot r)} (v : V) (i : Nat) :
    Optimistic.Between { record r with leaving := L, finalizing := F } justified (knows r) (heardRun r c W η) v (step r i) (4 * slotAt (step r i) + 6) (cutAt r v i).known := by
  have hv := hc.exec
  suffices key : ∀ i ≤ r.2.events.length, Optimistic.Between { record r with leaving := L, finalizing := F } justified (knows r) (heardRun r c W η) v (step r i) (4 * slotAt (step r i) + 6) (cutAt r v i).known by
    have h := key _ (min_le_right i _)
    rw [← step_min] at h
    unfold cutAt at h ⊢
    rwa [← atCut_min] at h
  intro i hi
  obtain ⟨t, g, -⟩ := good_cut hc ho v i
  obtain ⟨t1, g1⟩ := good_any hc ho v (step r i)
  obtain ⟨t2, g2⟩ := good_any hc ho v (4 * slotAt (step r i) + 6)
  have low := later_step hv v hi (step_time hv hi).1
  have up := step_later hv v (T := 4 * slotAt (step r i) + 6) hi ((step_time hv hi).2.trans_le (time_mono (slotAt_step _).1)) (by omega)
  have g : Good t (cutAt r v i) := g
  refine ⟨⟨low.has, up.has⟩, fun b hb a ha => has_below hc g hb ha, ⟨low.root_le g.honest (root_in g) (root_in g1), up.root_le g2.honest (root_in g2) (root_in g)⟩, ?_, fun p e => ?_⟩
  · refine (g.isStore.root_final (sound hc)).imp (fun e => congrArg (Place.mk · .open) (Slots.Name.ext e)) fun ⟨A, hA, i, e⟩ => ?_
    exact ⟨⟨⟨A.root⟩, .open⟩, ⟨A, hA, rfl, nofun⟩, i, congrArg (Option.map onSpot) e⟩
  · obtain ⟨q, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨A, hA, e⟩ := g.isStore.pair_justified (sound hc) e1
    exact ⟨⟨⟨A.root⟩, .open⟩, ⟨A, hA, rfl, nofun⟩, congrArg (Option.map onSpot) e⟩

omit [Ordered r] [Nonempty V] in
/-- The end of the run is no earlier than a moment. -/
theorem cutTime_horizon (hv : (epbsSystem ep V).Valid r) {i : Nat} (hi : i ≤ r.2.events.length) : r.2.cutTime i ≤ r.2.horizon := by
  rcases i with _ | k
  · exact (show r.2.ExecutionValid from hv).toStructuralValid.horizon_nonneg
  · exact (Family.cutTime_succ_mem hv hi).2

omit [Ordered r] in
/-- **Who is asked is up** as far as the level wants it. -/
theorem asked_up (hv : (epbsSystem ep V).Valid r) (c W η : Time) {v : V} {i s d : Nat} (h : (display r).reads v i) (h1 : 4 * s + d ≤ step r i) (h2 : slotAt (step r i) ≤ s + 1) : v ∈ (run r c W η).up s d := by
  obtain ⟨hi, -, hh, ha⟩ := h
  have h3 : time r (4 * s + d) ≤ r.2.cutTime i := (time_mono h1).trans (step_time hv hi).1
  exact .inl ⟨⟨fun hf => hh (r.2.faultyAt_mono h3 hf), fun u a b => ha u ((time_mono (T' := 4 * s + 0) (by omega)).trans a) (b.trans h3)⟩, h3.trans (cutTime_horizon hv hi)⟩

/-- **The moments of the engine fit the run of the level.** -/
theorem moments_fit (hc : Faithful r) {c W η : Time} (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) (ho : (honest r).Nonempty)
    {f : Finality.Record V (Spot r)} {H : Set V} (R : TodayEpbsQuick.Runs ep.k ep.c (committee r c W η) slot Slots.Name.root (run r c W η) (mail r) f justified (knows r) H (quick r)) {L F : Spot r → Set (V × Nat × Spot r)} :
    (moments r).Fit (quick r) (heardRun r c W η) { record r with leaving := L, finalizing := F } justified (knows r) where
  order := step_mono hc.exec
  knows v i := knows_fit hc ho c W η v i
  grows v i j h := by
    have hv := hc.exec
    obtain ⟨t, g, -⟩ := good_cut hc ho v i
    obtain ⟨t', g', -⟩ := good_cut hc ho v j
    have g : Good t (cutAt r v i) := g
    have g' : Good t' (cutAt r v j) := g'
    have L := later_cuts hv v h
    exact ⟨L.has, L.root_le g'.honest (root_in g') (root_in g)⟩
  goes v i j h hs := by
    have hv := hc.exec
    have hs : step r i / 4 = step r j / 4 := hs
    constructor
    · intro h1
      have h1 : (Reads.atCut r v i).node.ac.voted = ((step r i / 4 : Nat) : Int) := h1
      change (Reads.atCut r v j).node.ac.voted = ((step r j / 4 : Nat) : Int)
      rw [atCut_min, hs] at h1
      rw [atCut_min]
      refine voted_on hv (min_le_min_right _ h) h1 fun k a b => slot_steps hv ?_ ?_ (min_le_right _ _) a b
      · rw [← step_min, hs]
      · rw [← step_min]
    · intro h1
      have h1 : (cutAt r v i).ac.voted = ((step r i / 4 : Nat) : Int) ↔ (cutAt r v j).ac.voted = ((step r j / 4 : Nat) : Int) := h1
      change (done r v _ (if _ then 2 else 1) i).length ≤ (done r v _ (if _ then 2 else 1) j).length
      rw [show (if (cutAt r v i).ac.voted = ((step r i / 4 : Nat) : Int) then 2 else 1) = if (cutAt r v j).ac.voted = ((step r j / 4 : Nat) : Int) then 2 else 1 from by simp only [h1], hs]
      exact (done_prefix v _ _ h).length_le
  wrote v i w hw := by
    have hv := hc.exec
    have h : ∀ i ≤ r.2.events.length, w ∈ (moments r).writes (quick r) v i → w.block ∈ (cutAt r v i).has := fun i hi hw => by
      rw [writes_is hc v hi rfl] at hw
      exact (List.mem_append.1 hw).elim (done_has R hc) (done_has R hc)
    rcases le_total i r.2.events.length with hi | hi
    · exact h i hi hw
    · have e1 : cutAt r v i = cutAt r v r.2.events.length := by unfold cutAt; rw [atCut_min, min_eq_right hi]
      have e2 : step r i = step r r.2.events.length := by rw [step_min, min_eq_right hi]
      have e3 : ∀ s d, done r v s d i = done r v s d r.2.events.length := fun s d => (done_end hv v s d hi).trans (done_end hv v s d le_rfl).symm
      change w.block ∈ (cutAt r v i).has
      rw [e1]
      refine h _ le_rfl ?_
      have e4 : (moments r).writes (quick r) v i = (moments r).writes (quick r) v r.2.events.length := by
        refine writes_congr e2 ?_ ?_
        · change ((cutAt r v i).ac.voted = _) = ((cutAt r v _).ac.voted = _)
          rw [e1, e2]
        · change (done r v _ (if _ then 2 else 1) i).length = (done r v _ (if _ then 2 else 1) _).length
          rw [e3]
          simp only [e2, show (Reads.atCut r v i).node.ac.voted = (Reads.atCut r v r.2.events.length).node.ac.voted from congrArg (fun m : Moment r => m.ac.voted) e1]
      rwa [← e4]
  awake v i h := by
    have hv := hc.exec
    obtain ⟨h1, h2, h3⟩ := slotAt_step (step r i)
    exact ⟨asked_up hv c W η h (show 4 * slotAt (step r i) + (step r i - 4 * slotAt (step r i)) ≤ step r i by omega) (Nat.le_succ _),
      fun hj => asked_up (s := slotAt (step r i) - 1) (d := 6) hv c W η h (show 4 * (slotAt (step r i) - 1) + 6 ≤ step r i by
        have hj : 0 < slotAt (step r i) := hj
        have : 2 ≤ step r i := by by_contra h4; unfold slotAt at hj; omega
        have := h2 this
        omega) (by omega)⟩
  hears v i h := by
    have hv := hc.exec
    obtain ⟨hi, -, -, ha⟩ := h
    have h3 := (slotAt_step (step r i)).2.2
    have key := heads_step hv v hi (step_time hv hi).1 fun u a b => ha u ((time_mono (by unfold slotAt; omega)).trans a) b
    rintro j x ⟨y, t, hy, h⟩
    rw [show 4 * slotAt ((moments r).time i) + ((moments r).time i - 4 * slotAt ((moments r).time i)) = step r i from Nat.add_sub_cancel' h3] at hy
    exact ⟨y, t, key hy, h⟩
  genuine v i h x X hX := by
    have hv := hc.exec
    obtain ⟨hi, -⟩ := h
    obtain ⟨y, t, hy, ht, hs, e⟩ := id hX
    have h := held_genuine hc c W η hW hη hi (s := slotAt (step r i)) ((step_time hv hi).2.le.trans (time_mono (slotAt_step _).1)) (.inl ⟨y, t, rfl, hy⟩) hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨h.1.imp_right fun h1 => ⟨h1, _, .inr (.inr ⟨v, i, hi, hX⟩)⟩, fun hx => congrArg (target r _) (h.2 hx).1.symm⟩

/-- **A vote that a node has fits its slot.** -/
theorem moments_fits (hc : Faithful r) (ho : (honest r).Nonempty) (v : V) (i : Nat) : ∀ x X, (x, X) ∈ (moments r).votes v i → (∃ u t, X ∈ (EpbsRun.at r u t).has) → X.Fits slot (slotAt (step r i)) := by
  rintro x X hX ⟨u, t, A, hA, e, -⟩
  obtain ⟨y, t', -, -, -, e'⟩ := hX
  obtain rfl := (Prod.mk.inj e').2
  obtain ⟨_, h⟩ := good_any hc ho u t
  exact fits_of hc (h.honest hA) e

end Consensus.Layers.Slots.EpbsRun
end
