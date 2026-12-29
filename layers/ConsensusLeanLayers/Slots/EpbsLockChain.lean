module
public import ConsensusLeanLayers.Slots.EpbsLate
public import ConsensusLeanLayers.Slots.EpbsSaved
import ConsensusLeanLayers.Slots.EpbsCounts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The locks of an ePBS node through a run

`begins`: whenever a slot begins, a node has the locks of the level. So it has them at each check,
each vote and each count. `quick_may` follows: each early confirmation is allowed when it comes
(`Quick.Rule.may`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V] [Ordered r]

/-- **Blocks grow and the root climbs** from cut to cut. -/
theorem cut_later (hc : Faithful r) (v : V) {k k' : Nat} (h : k ≤ k') : (cutAt r v k).fg.tree ⊆ (cutAt r v k').fg.tree ∧ (cutAt r v k).root ≤ (cutAt r v k').root := by
  induction k', h using Nat.le_induction with
  | base => exact ⟨subset_rfl, le_rfl⟩
  | succ k' _ ih =>
    suffices h : (cutAt r v k').fg.tree ⊆ (cutAt r v (k' + 1)).fg.tree ∧ (cutAt r v k').root ≤ (cutAt r v (k' + 1)).root from ⟨ih.1.trans h.1, ih.2.trans h.2⟩
    by_cases hy : ∃ ev, r.2.events[k']? = some ev ∧ ev.node = v
    · obtain ⟨ev, hev, hy⟩ := hy
      exact before_end hc (List.getElem?_eq_some_iff.1 hev).1 (by rw [evtTime_of_getElem hev, ← hy]; exact (show r.2.ExecutionValid from hc.exec).honest_only ev (List.mem_of_getElem? hev)) 0
    · rw [show cutAt r v (k' + 1) = cutAt r v k' from by unfold cutAt; rw [(event_other (r := r) (y := v) (i := k') fun ev he h => hy ⟨ev, he, h⟩).2]]
      exact ⟨subset_rfl, le_rfl⟩

theorem Counted.mono {m m' : Moment r} {s : Nat} {S : Stock (Spot r)} (K : Counted m s S) (h1 : m'.ac.locks = m.ac.locks) (h3 : m.fg.tree ⊆ m'.fg.tree) (h4 : m.root ≤ m'.root) : Counted m' s S :=
  ⟨h1 ▸ K.1.mono (fun _ ⟨A, hA, e⟩ => ⟨A, h3 hA, e⟩) h4, K.2⟩

/-- **The next slot begins** with the locks that still bind. -/
theorem Counted.next {m : Moment r} {s : Nat} {S : Stock (Spot r)} (K : Counted m s S) (hS : S.new = ∅) : Tracks m (s + 1) ⟨{L ∈ S.older | s + 2 ≤ L.last}, {L ∈ S.recent | s + 2 ≤ L.last}, ∅⟩ :=
  ⟨K.1.next hS (Nat.le_succ _), fun A hA B hB => K.2 A (hA.elim (fun h => h.elim (fun h => .inl (.inl h.1)) fun h => .inl (.inr h.1)) nofun) B (hB.elim (fun h => h.elim (fun h => .inl (.inl h.1)) fun h => .inl (.inr h.1)) nofun)⟩

section
variable (r) (c W η : Time)

/-- The locks of node `v` when it counts slot `s`: after its vote in slot `s + 1`, and all early writes of this slot. -/
noncomputable abbrev full (v : V) (s : Nat) : Stock (Spot r) :=
  writing r s ((quick r).after (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (run r c W η) v s (first r c W η v s)) (quick r v (s + 1) 2)
end

/-- **At the count of slot `s`** the node has these locks, and each write was allowed. -/
theorem Prog.count (hc : Faithful r) {c W η : Time} {v : V} {s : Nat} (P : Prog r c W η v s [] [] [] (cutAt r v (cut r (4 * (s + 1))))) :
    Tracks (cutAt r v (cut r (4 * s + 6))) s (full r c W η v s) ∧ Allowed r c W η s (first r c W η v s) (quick r v (s + 1) 1) ∧
      Allowed r c W η s ((quick r).after (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (run r c W η) v s (first r c W η v s)) (quick r v (s + 1) 2) := by
  classical
  have key := P.cuts hc (cut_le (time_mono (by omega))) (le_refl (cut r (4 * s + 6)))
  rw [done_all hc, done_all hc] at key
  obtain ⟨⟨-, h1⟩, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4, h5⟩⟩ := key
  · have e : (quick r).after (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (run r c W η) v s (first r c W η v s) = writing r s (first r c W η v s) (quick r v (s + 1) 1) := ite_eq_right fun h => h2 (up_voted hc h)
    unfold full
    rw [e, h3]
    exact ⟨h4, h1, trivial⟩
  · have e : (quick r).after (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (run r c W η) v s (first r c W η v s) = voting r c W η v s (writing r s (first r c W η v s) (quick r v (s + 1) 1)) := ite_eq_left h3
    unfold full
    rw [e]
    exact ⟨h5, h1, h4⟩

/-! ## The count -/

section
variable (r) (c W η : Time)

/-- The locks of node `v` once slot `s` is counted. -/
noncomputable abbrev after (v : V) (s : Nat) : Stock (Spot r) := (quick r).counted (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (run r c W η) v s (first r c W η v s)
end

/-- A slot without a result writes no lock. -/
theorem after_none {c W η : Time} {v : V} {s : Nat} (h : (run r c W η).result v s = none) : after r c W η v s = ⟨(full r c W η v s).older ∪ (full r c W η v s).recent, (full r c W η v s).new, ∅⟩ := by
  classical
  have hk := (params r).two_le_k
  unfold after Chain.Quick.counted
  dsimp only
  rw [h, ite_eq_left rfl]
  refine congrArg (fun X => (⟨X, _, ∅⟩ : Stock (Spot r))) ?_
  refine Set.union_eq_self_of_subset_right ?_
  rintro _ ⟨⟨L, hL, rfl⟩, -⟩
  exfalso
  have no : ∀ R, ((run r c W η).notes v s).result ≠ some R := fun R hR => by
    have : (run r c W η).result v s = some R := hR
    rw [h] at this; cases this
  rcases hL with ⟨-, h1, -⟩ | ⟨-, -, -, h1⟩
  · obtain ⟨R, h2, -⟩ := h1.2 s le_rfl (by have : 2 ≤ ep.k := hk; omega)
    exact no R h2
  · obtain ⟨R, h2, -⟩ := h1.1.1.1
    exact no R h2

/-- With a result it writes those of `Good.count`. -/
theorem after_some {c W η : Time} {v : V} {s : Nat} {X : Spot r} (h : (run r c W η).result v s = some X) :
    after r c W η v s = tallied (params r) (limits r v (4 * s + 6)) (committee r c W η) s (fun i _ => (run r c W η).notes v i) (full r c W η v s) := by
  classical
  unfold after Chain.Quick.counted
  dsimp only
  rw [h, ite_eq_right (Option.some_ne_none X)]
  rfl

omit [Nonempty V] [Ordered r] in
/-- What a tick at the count does to the locks. -/
theorem tick_locks {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n) {t : Time} (k : Fin sp.n) (hΔ : 0 < sp.Δ) (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) (h0 : sp.slot t ≠ 0) :
    (AC.joined sp A t → (AC.tick sp A Φ t k).1.locks = (AC.regular sp A Φ t (sp.slot t - 1)).locks) ∧ (¬ AC.joined sp A t → (AC.tick sp A Φ t k).1.locks = A.locks) := by
  classical
  unfold AC.tick
  dsimp only
  constructor
  · intro hj
    rw [ite_eq_right (not_not.2 hj), ite_eq_right fun h => ?_, ite_eq_left ht, ite_eq_right h0]
    · split <;> rfl
    · linarith
  · intro hj
    rw [ite_eq_left hj]

omit [Ordered r] in
/-- The locks at the next slot are those right after the count. -/
theorem locks_until (hc : Faithful r) (v : V) {s k : Nat} (h1 : cut r (4 * s + 6) ≤ k) (hn : ∀ l : Nat, k ≤ l → r.2.events[l]? ≠ some (Model.Event.tick v (time r (4 * s + 6)))) : ∀ k', k ≤ k' → k' ≤ cut r (4 * (s + 1 + 1)) → (Reads.atCut r v k').node.ac.locks = (Reads.atCut r v k).node.ac.locks := by
  intro k' hk
  induction k', hk using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ k' hk ih => exact fun h2 => (locks_late hc v (h1.trans hk) (Nat.lt_of_succ_le h2) (hn k' hk)).1.trans (ih (Nat.le_of_succ_le h2))

omit [Ordered r] in
/-- **The tick that counts slot `s`**: only its first call changes the locks. -/
theorem count_call (hc : Faithful r) {v : V} {s i : Nat} (hi : r.2.events[i]? = some (Model.Event.tick v (time r (4 * s + 6)))) :
    ∃ x₀, let T := (AC.tick (params r) (withInput (Reads.atCut r v i).node x₀).ac (Reads.atCut r v i).node.fg.toFrame (time r (4 * s + 6)) (r.2.ownKey v)).1.locks
      (Reads.atCut r v (i + 1)).node.ac.locks = T ∧ ∀ (j : Nat) e, (eventLog r v i)[j + 1]? = some e → (e.acPre : State (Fintype.card V)).locks = T := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hil := (List.getElem?_eq_some_iff.1 hi).1
  have hti : evtTime r i = time r (4 * s + 6) := evtTime_of_getElem hi
  have e6 := (slot_count (r := r) s).2
  have hh : r.2.point.HonestAt v (time r (4 * s + 6)) := (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? hi)
  have h0 : 0 ≤ time r (4 * s + 6) := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  have hf : Fine (sp := params r) (time r (4 * s + 6)) (Reads.atCut r v i).node.ac (Reads.atCut r v i).node.fg := fine_atCut hv v i h0 fun _ hl _ => hti ▸ evtTime_mono hv hl.le hil
  obtain ⟨x₀, ℓ', e0, p⟩ := event_path hv v hi rfl
  refine ⟨x₀, ?_⟩
  intro T
  have hf' : Fine (sp := params r) (time r (4 * s + 6)) (withInput (Reads.atCut r v i).node x₀).ac (Reads.atCut r v i).node.fg := hf.quiet ⟨_, x₀, rfl⟩ fun _ h => h
  have hth := event_thread hv v i
  rw [e0] at hth
  obtain ⟨-, -, hth⟩ := hth
  have key := hth.through (fun _ z => z.1 = T) ?_ fun j e he hfg hI => ?_
  · exact ⟨key.1, fun j e he => key.2 j e (by rw [e0] at he; exact he)⟩
  · change (AC.tick (params r) (eraseState (withInput (Reads.atCut r v i).node x₀).ac) (eraseFrame (Reads.atCut r v i).node.fg.toFrame) (time r (4 * s + 6)) (r.2.ownKey v)).1.locks = _
    exact congrArg₂ (fun A Φ => (AC.tick (params r) A Φ (time r (4 * s + 6)) (r.2.ownKey v)).1.locks) hf'.erased hf'.frame
  · refine Eq.trans ?_ hI
    rcases hcut : e.cut with a | ℓ
    · exact congrArg Prod.fst (hfg fun a h => by rw [hcut] at h; cases h)
    have he' : (eventLog r v i)[j + 1]? = some e := by rw [e0]; exact he
    change e.acPost.locks = e.acPre.locks
    rw [(good_call hc he' hcut (by rw [hti]; exact hh)).2.2.1, hti]
    refine step_late (sp := params r) _ hΔ e6.symm.le _ fun h => ?_
    have : False := (p.calls he hcut).elim (fun h' => h'.2 h) fun ⟨B, h'⟩ => by rw [h] at h'; cases h'
    exact this.elim

/-- **The count of slot `s`**: once it is done the node has the locks of the level, until the slot is over. -/
theorem counted_from (hc : Faithful r) {c W η : Time} {v : V} {s : Nat} (K : Tracks (cutAt r v (cut r (4 * s + 6))) s (full r c W η v s)) {n : Nat} (h1 : cut r (4 * s + 6) ≤ n) (h2 : n ≤ cut r (4 * (s + 1 + 1)))
    (done : ∀ l : Nat, n ≤ l → r.2.events[l]? ≠ some (Model.Event.tick v (time r (4 * s + 6)))) : Counted (cutAt r v n) s (after r c W η v s) := by
  classical
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  by_cases ht : ∃ i : Nat, r.2.events[i]? = some (Model.Event.tick v (time r (4 * s + 6)))
  swap
  · -- it does not count
    have hn : ∀ l : Nat, r.2.events[l]? ≠ some (Model.Event.tick v (time r (4 * s + 6))) := fun l h => ht ⟨l, h⟩
    have hres : (run r c W η).result v s = none := by
      rw [result_eq hv c W η (le_refl r.2.events.length) fun k _ => hn k, saved_early hv fun k _ => hn k]; rfl
    rw [after_none hres]
    exact K.skip.mono (locks_until hc v le_rfl (fun l _ => hn l) _ h1 h2) (cut_later hc v h1).1 (cut_later hc v h1).2
  obtain ⟨i, hi⟩ := ht
  have hil := (List.getElem?_eq_some_iff.1 hi).1
  have hti : evtTime r i = time r (4 * s + 6) := evtTime_of_getElem hi
  have hci : cut r (4 * s + 6) ≤ i := not_lt.1 fun h => ((lt_cut hv hi).1 h).elim (lt_irrefl _) fun h => absurd h.2 Nat.one_ne_zero
  have hid : i < n := not_le.1 fun h => done i h hi
  have hsame := atTick_eq hv hi
  have only : ∀ l : Nat, i + 1 ≤ l → r.2.events[l]? ≠ some (Model.Event.tick v (time r (4 * s + 6))) := fun l hl h => by
    have hll := (List.getElem?_eq_some_iff.1 h).1
    have := (List.Nodup.getElem_inj_iff (show r.2.ExecutionValid from hv).toStructuralValid.nodup (hi := hil) (hj := hll)).1 (by rw [(List.getElem?_eq_some_iff.1 hi).2, (List.getElem?_eq_some_iff.1 h).2])
    omega
  have hs : (params r).slot (time r (4 * s + 6)) = s + 1 := slot_at (time_mono (by omega)) (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * s + 6 < 4 * (s + 1 + 1))) hΔ)
  have e6 : time r (4 * s + 6) = (params r).ts ((params r).slot (time r (4 * s + 6))) + 2 * (params r).Δ := by
    rw [hs]
    change ((4 * s + 6 : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC
    push_cast; ring
  have hh : r.2.point.HonestAt v (time r (4 * s + 6)) := (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? hi)
  have h0 : 0 ≤ time r (4 * s + 6) := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  have hf : Fine (sp := params r) (time r (4 * s + 6)) (Reads.atCut r v i).node.ac (Reads.atCut r v i).node.fg := fine_atCut hv v i h0 fun _ hl _ => hti ▸ evtTime_mono hv hl.le hil
  obtain ⟨x₀, first_call, -⟩ := count_call hc hi
  -- the state that the tick reads
  set A : State (Fintype.card V) := (withInput (Reads.atCut r v i).node x₀).ac with hA
  have hf' : Fine (sp := params r) (time r (4 * s + 6)) A (Reads.atCut r v i).node.fg := hf.quiet ⟨_, x₀, rfl⟩ fun _ h => h
  set Φ := (Reads.atCut r v i).node.fg.toFrame with hΦ
  set D := EpbsRules.counts (params r) A Φ s with hD
  have hjA : AC.joined (params r) A (time r (4 * s + 6)) ↔ AC.joined (params r) (Reads.atCut r v i).node.ac (time r (4 * s + 6)) := Iff.rfl
  obtain ⟨tl1, tl2⟩ := tick_locks A Φ (r.2.ownKey v) (sp := params r) hΔ e6 (by rw [hs]; omega)
  rw [hs, Nat.add_sub_cancel] at tl1
  have hsaved : savedAt r v (i + 1) s = if AC.joined (params r) A (time r (4 * s + 6)) then Confirmation.getConfirmation Φ s D else none := by
    have h1 := (tick_event_saved hv hi).1
    have old : savedAt r v i s = none := saved_early hv fun k hk h => by
      have := only
      have hkl := (List.getElem?_eq_some_iff.1 h).1
      have := (List.Nodup.getElem_inj_iff (show r.2.ExecutionValid from hv).toStructuralValid.nodup (hi := hil) (hj := hkl)).1 (by rw [(List.getElem?_eq_some_iff.1 hi).2, (List.getElem?_eq_some_iff.1 h).2])
      omega
    rw [h1]
    by_cases hj : AC.joined (params r) A (time r (4 * s + 6))
    · rw [ite_eq_left hj]
      refine (congrFun (ite_eq_left (⟨hj, e6, by rw [show (paramsOf r v).slot (time r (4 * s + 6)) = s + 1 from hs]; omega⟩ : _ ∧ _ ∧ _)) _).trans ?_
      rw [show (paramsOf r v).slot (time r (4 * s + 6)) = s + 1 from hs, Nat.add_sub_cancel, Function.update_self]
      rfl
    · rw [ite_eq_right hj]
      exact (congrFun (ite_eq_right fun h => hj h.1) _).trans old
  have hres : (run r c W η).result v s = (savedAt r v (i + 1) s).map (spot r) := result_eq hv c W η hil fun k hk => only k hk
  have hlast := locks_until hc v (hci.trans (Nat.le_succ i)) only n hid h2
  have K' : Tracks (cutAt r v i) s (full r c W η v s) := by
    unfold cutAt at K ⊢; rw [hsame]; exact K
  have hL := cut_later hc v hid.le
  by_cases hx : AC.joined (params r) A (time r (4 * s + 6)) ∧ ∃ x, Confirmation.getConfirmation Φ s D = some x
  swap
  · have hnone : savedAt r v (i + 1) s = none := by
      rw [hsaved]
      split_ifs with hj
      · rcases h : Confirmation.getConfirmation Φ s D with _ | x
        · rfl
        · exact (hx ⟨hj, x, h⟩).elim
      · rfl
    rw [after_none (by rw [hres, hnone]; rfl)]
    refine K'.skip.mono ?_ hL.1 hL.2
    refine hlast.trans (first_call.trans ?_)
    by_cases hj : AC.joined (params r) A (time r (4 * s + 6))
    · refine (tl1 hj).trans ((regular_none ?_).trans rfl)
      rcases h : Confirmation.getConfirmation Φ s D with _ | x
      · rfl
      · exact (hx ⟨hj, x, h⟩).elim
    · exact (tl2 hj).trans rfl
  obtain ⟨hj, x, hx⟩ := hx
  have hsome : (run r c W η).result v s = some (spot r x) := by rw [hres, hsaved, ite_eq_left hj, hx]; rfl
  rw [after_some hsome]
  have haw := joined_awake hv (v := v) (k := i) (.inl (by rw [hti]; exact hi)) (by rw [hti]; exact hj)
  rw [hti, show (paramsOf r v).slot (time r (4 * s + 6)) = s + 1 from hs, Nat.add_sub_cancel] at haw
  have hS := count_votes hc c W η (s := s) hh fun u a b => haw u ((time_mono (by omega)).trans a) b
  have hat : atTick r v (4 * s + 6) = cutAt r v i := by unfold atTick cutAt; rw [hsame]
  have hlim : limits r v (4 * s + 6) = (⟨A, (Reads.atCut r v i).node.fg⟩ : Moment r).known.limits (record r) := by
    change (EpbsRun.at r v (4 * s + 6)).known.limits (record r) = _
    rw [at_eq (by omega), hat]
    rfl
  dsimp only at hS
  rw [hat] at hS
  have g : Good (time r (4 * s + 6)) (⟨A, (Reads.atCut r v i).node.fg⟩ : Moment r) := ⟨hf', (good_atCut hv hil.le h0 (fun k hk => hti ▸ evtTime_mono hv hk.le hil) hh).honest⟩
  have key := g.count hc (c := c) (W := W) (η := η) hs (S := full r c W η v s) K' (L := ⟨(run r c W η).seen v s 6, ((run r c W η).look v s 2 (4 * s + 6)).resolved, 4 * s + 6⟩) hS hx (fun i _ => (run r c W η).notes v i)
    (by unfold Chain.Run.notes; rw [hsome]) (fun j hj => (saved_neg hv v hj i).1) (fun j hj => ?_) fun j w hw => ?_
  · rw [hlim]
    exact key.1.mono (hlast.trans (first_call.trans (tl1 hj))) hL.1 hL.2
  · refine result_eq hv c W η hil.le fun k hk h => ?_
    have h1 := evtTime_mono hv hk (List.getElem?_eq_some_iff.1 h).1
    rw [hti, show evtTime r k = _ from evtTime_of_getElem h] at h1
    exact absurd h1 (not_le.2 (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * j + 6 < 4 * s + 6)) hΔ))
  · exact saved_in hv v hw

/-- So it has them when the next slot begins. -/
theorem counted_at (hc : Faithful r) {c W η : Time} {v : V} {s : Nat} (K : Tracks (cutAt r v (cut r (4 * s + 6))) s (full r c W η v s)) : Counted (cutAt r v (cut r (4 * (s + 1 + 1)))) s (after r c W η v s) :=
  counted_from hc K (cut_le (time_mono (by omega))) le_rfl fun l hl h => by
    have := (event_between (T' := 0) hc.exec h Nat.one_ne_zero).1 hl
    rw [show evtTime r l = _ from evtTime_of_getElem h] at this
    exact absurd this (not_le.2 (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * s + 6 < 4 * (s + 1 + 1))) r.1.ΔAC_pos))

/-! ## From slot to slot -/

/-- **Each slot begins with the locks of the level.** -/
theorem begins (hc : Faithful r) (c W η : Time) (v : V) : ∀ s, Prog r c W η v s [] [] [] (cutAt r v (cut r (4 * (s + 1)))) := by
  intro s
  refine ⟨⟨fun _ h => (List.not_mem_nil h).elim, trivial⟩, .inl ⟨(voted_before hc.exec v (s + 1) _ le_rfl).ne, rfl, ?_⟩⟩
  induction s with
  | zero =>
    have h : (cutAt r v (cut r (4 * (0 + 1)))).ac.locks = [] := locks_start hc v _ le_rfl
    exact ⟨h ▸ .init, fun A hA => (hA.elim (fun h => h.elim id id) id).elim⟩
  | succ s ih =>
    have P : Prog r c W η v s [] [] [] (cutAt r v (cut r (4 * (s + 1)))) := ⟨⟨fun _ h => (List.not_mem_nil h).elim, trivial⟩, .inl ⟨(voted_before hc.exec v (s + 1) _ le_rfl).ne, rfl, ih⟩⟩
    exact (counted_at hc (P.count hc).1).next rfl

/-- **Each early confirmation is allowed** when it comes. -/
theorem quick_may (hc : Faithful r) (c W η : Time) (v : V) (s : Nat) : let S := (quick r).stock (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (run r c W η) v s
    S.AllowsAll (fun _ A => A.ncard) (committee r c W η) (TodayEpbsQuick.fresh ep.k ep.c) (s + 1) (quick r v (s + 1) 1) ∧
      ((quick r).after (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (run r c W η) v s S).AllowsAll (fun _ A => A.ncard) (committee r c W η) (TodayEpbsQuick.fresh ep.k ep.c) (s + 1) (quick r v (s + 1) 2) :=
  ((begins hc c W η v s).count hc).2

/-- **A proposer** has the locks of the level when its slot begins. -/
theorem locks_proposal (hc : Faithful r) (c W η : Time) (v : V) (s : Nat) : Tracks (atTick r v (4 * (s + 1))) s (first r c W η v s) :=
  ((begins hc c W η v s).2.resolve_right fun h => (voted_before hc.exec v (s + 1) _ le_rfl).ne h.1).2.2

/-- **And whoever counts** has them, also if it slept through the vote. -/
theorem locks_count (hc : Faithful r) (c W η : Time) (v : V) (s : Nat) : Tracks (atTick r v (4 * s + 6)) s (full r c W η v s) := ((begins hc c W η v s).count hc).1

/-- info: 'Consensus.Layers.Slots.EpbsRun.quick_may' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quick_may
/-- info: 'Consensus.Layers.Slots.EpbsRun.locks_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locks_count

end Consensus.Layers.Slots.EpbsRun
end
