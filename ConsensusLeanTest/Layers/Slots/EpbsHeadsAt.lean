module
public import ConsensusLeanTest.Layers.Slots.EpbsAsks
import ConsensusLeanTest.Layers.Slots.EpbsHeard
import ConsensusLeanTest.Layers.Slots.EpbsLooks
import ConsensusLeanTest.Layers.Slots.EpbsKnows
import ConsensusLeanTest.Layers.Slots.EpbsKeepLocks
import ConsensusLeanTest.Layers.Slots.EpbsOutput
import ConsensusLeanTest.Layers.Slots.EpbsStock
import ConsensusLeanTest.Layers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The locks and the head of an ePBS node that is asked

* `asked_locks`: a node that is asked has the locks of the level at this moment.
* `asked_head`: so its head is one that the level lets it compute from what it has. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules
open Optimistic (Moments)

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V] [Ordered r]

/-! ## The locks at a moment -/

section
variable {W B T : Type} [PartialOrder B] [OrderBot B] {M : Moments W B T} {q : Chain.Quick W B} {R : Chain.Run W B} {Λ : Locks W B} {Φ : W → (time : Nat) → Framed.Limits B} {e : Fresh B} {b : Chain.Ballot W B} {v : W} {m : T}

private theorem stock_zero (h : M.time m / 4 = 0) : M.stock q R Λ Φ e b v m = ⟨∅, ∅, ∅⟩ := by
  unfold Moments.stock
  rw [h]

open Classical in
private theorem stock_succ {s : Nat} (h : M.time m / 4 = s + 1) : M.stock q R Λ Φ e b v m =
    if 4 * s + 6 ≤ M.time m then q.counted Λ Φ e b R v s (q.stock Λ Φ e b R v s)
    else if M.voted v m then ((q v (s + 1) 2).take (M.since v m)).foldl (Stock.write e (s + 1)) (q.after Λ Φ e b R v s (q.stock Λ Φ e b R v s))
    else ((q v (s + 1) 1).take (M.since v m)).foldl (Stock.write e (s + 1)) (q.stock Λ Φ e b R v s) := by
  unfold Moments.stock
  rw [h]
end

variable (r) in
/-- The locks of a node at a moment, as the level has them. -/
noncomputable abbrev stockAt (c W η : Time) (v : V) (i : Nat) : Stock (Spot r) :=
  (moments r).stock (quick r) (heardRun r c W η) (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (TodayEpbsQuick.votes slot Slots.Name.root (limits r) (heardRun r c W η) (mail r)) v i

omit [Ordered r] in
/-- **Who is asked has acted**, so nothing is left to do of the steps up to then. -/
theorem asked_ticked (hv : (epbsSystem ep V).Valid r) {v : V} {i T : Nat} (h : (display r).reads v i) (h1 : 0 < step r i) (hT : T ≤ step r i) : cut r T ≤ i ∧ ∀ l : Nat, i ≤ l → r.2.events[l]? ≠ some (.tick v (time r T)) := by
  obtain ⟨hi, hclk, -, ha⟩ := h
  have h2 := (step_time hv hi).1
  have h3 : time r (4 * (slotAt (step r i) - 1)) < time r (step r i) := mul_lt_mul_of_pos_right (by exact_mod_cast (by unfold slotAt; omega : 4 * (slotAt (step r i) - 1) < step r i)) r.1.ΔAC_pos
  have h4 : 0 ≤ time r (4 * (slotAt (step r i) - 1)) := mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
  have h5 := h3.trans_le h2
  exact ticked hv hi hclk (h4.trans_lt h5) (ha _ (Int.le_sub_one_of_lt h5) (Int.sub_le_self _ (by decide))) ((time_mono hT).trans h2)

/-- **Who is asked has the locks of the level** at this moment. -/
theorem asked_locks (hc : Clean r) (c W η : Time) {v : V} {i : Nat} (h : (display r).reads v i) :
    (∃ n, Stocked Slots.Name.root (cutAt r v i).blocks (cutAt r v i).root (cutAt r v i).ac.locks n (step r i / 4) (stockAt r c W η v i)) ∧ Chained (stockAt r c W η v i) ∧ (step r i / 4 = 0 → stockAt r c W η v i = ⟨∅, ∅, ∅⟩) := by
  classical
  have hv := hc.exec
  have hi := h.1
  have hlt := (step_time hv hi).2
  rcases hT : step r i / 4 with _ | s
  · have e : stockAt r c W η v i = ⟨∅, ∅, ∅⟩ := stock_zero hT
    have hl : (cutAt r v i).ac.locks = [] := locks_start hc v i (before_cut hv hi (hlt.trans_le (time_mono (by omega))))
    rw [e, hl]
    exact ⟨⟨0, .init⟩, fun A hA => (hA.elim (fun h => h.elim id id) id).elim, fun _ => rfl⟩
  have h0 : 0 < step r i := by omega
  have eS : (quick r).stock (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (TodayEpbsQuick.votes slot Slots.Name.root (limits r) (heardRun r c W η) (mail r)) (heardRun r c W η) v s = first r c W η v s := heard_stock v s
  have take' : ∀ d, (quick r v (s + 1) d).take (done r v (s + 1) d i).length = done r v (s + 1) d i := fun d => (List.prefix_iff_eq_take.1 (done_quick hv v _ d i)).symm
  have P := begins hc c W η v s
  suffices key : ∃ n, Stocked Slots.Name.root (cutAt r v i).blocks (cutAt r v i).root (cutAt r v i).ac.locks n (s + 1) (stockAt r c W η v i) ∧ Chained (stockAt r c W η v i) from
    ⟨key.imp fun _ => And.left, key.choose_spec.2, fun h => absurd h (Nat.succ_ne_zero s)⟩
  have e := stock_succ (M := moments r) (q := quick r) (R := heardRun r c W η) (Λ := lockRule r c W η) (Φ := limits r) (e := TodayEpbsQuick.fresh ep.k ep.c) (b := TodayEpbsQuick.votes slot Slots.Name.root (limits r) (heardRun r c W η) (mail r)) (v := v) (m := i) (s := s) hT
  rw [eS] at e
  change stockAt r c W η v i = _ at e
  rw [e]
  by_cases h6 : 4 * s + 6 ≤ step r i
  · rw [ite_eq_left (show 4 * s + 6 ≤ (moments r).time i from h6)]
    obtain ⟨a, b⟩ := asked_ticked hv h h0 h6
    exact ⟨s + 1, counted_from hc (P.count hc).1 a (before_cut hv hi (hlt.trans_le (time_mono (by omega)))) b⟩
  rw [ite_eq_right (show ¬ 4 * s + 6 ≤ (moments r).time i from h6)]
  have a := (asked_ticked hv h h0 (T := 4 * (s + 1)) (by omega)).1
  rcases (P.cuts hc a (before_cut hv hi (hlt.trans_le (time_mono (by omega))))).2 with ⟨h1, -, h3⟩ | ⟨h1, hu, -, h3⟩
  · have hn : ¬ (moments r).voted v i := by
      change ¬ (cutAt r v i).ac.voted = ((step r i / 4 : Nat) : Int)
      rw [hT]; exact h1
    have e1 : (moments r).since v i = (done r v (s + 1) 1 i).length := by
      change (done r v (step r i / 4) (if (cutAt r v i).ac.voted = ((step r i / 4 : Nat) : Int) then 2 else 1) i).length = _
      rw [hT, ite_eq_right h1]
    rw [ite_eq_right hn, e1, take']
    exact ⟨s, h3⟩
  · have hn : (moments r).voted v i := by
      change (cutAt r v i).ac.voted = ((step r i / 4 : Nat) : Int)
      rw [hT]; exact h1
    have e1 : (moments r).since v i = (done r v (s + 1) 2 i).length := by
      change (done r v (step r i / 4) (if (cutAt r v i).ac.voted = ((step r i / 4 : Nat) : Int) then 2 else 1) i).length = _
      rw [hT, ite_eq_left h1]
    rw [ite_eq_left hn, e1, take']
    rw [done_voted hv hi hT h1] at h3
    have e2 : (quick r).after (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (TodayEpbsQuick.votes slot Slots.Name.root (limits r) (heardRun r c W η) (mail r)) (heardRun r c W η) v s (first r c W η v s) =
        voting r c W η v s (writing r s (first r c W η v s) (quick r v (s + 1) 1)) := ite_eq_left (show v ∈ (heardRun r c W η).up s 5 from hu)
    rw [e2]
    exact ⟨s, h3⟩

/-! ## The head -/

private theorem views_proposer {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n) {t : Time} {s : Nat} (h : sp.slot t = s + 1) : AC.views sp A Φ t true = A.headView Φ s ⊤ := by
  unfold AC.views
  simp only [h, Nat.succ_ne_zero, dite_false, dite_true, ite_true, Nat.add_sub_cancel]

/-- **The head of a node that is asked** is one that the level lets it compute. -/
theorem asked_head (hc : Clean r) (c W η : Time) {v : V} {i : Nat} (h : (display r).reads v i) : ∃ tie, TodayEpbsQuick.HeadFrom slot Slots.Name.root tie ((cutAt r v i).known.limits (record r))
    ((moments r).live (quick r) (heardRun r c W η) (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (TodayEpbsQuick.votes slot Slots.Name.root (limits r) (heardRun r c W η) (mail r)) v i)
      (step r i / 4) ((moments r).view v i) (headThen r v i) := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hi, hclk, hh, -⟩ := id h
  obtain ⟨hlo, hlt⟩ := step_time hv hi
  have g : Good (r.2.cutTime i) (cutAt r v i) := good_atCut hv hi (cutTime_pos hv hi) (fun k hk => (event_side hv hi (hk.trans_le hi)).1 hk) hh
  have S := g.sees hc
  have hslot := slot_step hv hi
  obtain ⟨⟨n, K⟩, one, empty⟩ := asked_locks hc c W η h
  obtain ⟨X, hX, hXi, eX⟩ := Stocked.anchor (sp := params r) (A := (cutAt r v i).ac) (t := r.2.cutTime i) S (g.inFrame hc) (hslot.symm ▸ K) (one.stored (Reading.tree (sound hc)) _)
  have eA : ∀ (Q : Stock (Spot r)) l, (Q.stored l).all = l.store Q.all := fun Q l => by
    change l.store Q.older ∪ l.store Q.recent ∪ l.store Q.new = l.store (Q.older ∪ Q.recent ∪ Q.new)
    unfold Framed.Limits.store
    rw [Set.image_union, Set.image_union]
  rw [eA] at hX
  have hlive : (moments r).live (quick r) (heardRun r c W η) (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (TodayEpbsQuick.votes slot Slots.Name.root (limits r) (heardRun r c W η) (mail r)) v i = Chain.Lock.block '' (stockAt r c W η v i).all := by
    refine congrArg _ (Set.ext fun L => and_iff_left_of_imp fun hL => ?_)
    obtain ⟨o, ho⟩ := part_all.1 hL
    exact K.last o L ho
  rw [hlive]
  have hX' := start_fits S (g.root_cross hc) hX
  have e1 : ∀ s : Nat, time r (4 * s + 2) = (params r).ts (s : Int) + 2 * (params r).Δ := fun s => by
    change ((4 * s + 2 : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * (s : Int) + 2 * r.1.ΔAC
    push_cast; ring
  have vS := g.sameHeads hc (s := slotAt (step r i)) (hlt.trans_le (time_mono (by unfold slotAt; omega))) (step r i)
  have hD : (cutAt r v i).ac.headView (cutAt r v i).fg.toFrame (slotAt (step r i)) ⊤ = (if (params r).ts ((step r i / 4 : Nat) : Int) + 2 * (params r).Δ ≤ r.2.cutTime i then (cutAt r v i).ac.headView (cutAt r v i).fg.toFrame (step r i / 4 : Nat) ⊤ else AC.views (params r) (cutAt r v i).ac (cutAt r v i).fg.toFrame (r.2.cutTime i) true) ∨ step r i / 4 = 0 ∧ X.payload = .open := by
    let heads := fun s : Nat => (cutAt r v i).ac.headView (cutAt r v i).fg.toFrame s ⊤
    by_cases h2 : 2 ≤ step r i % 4
    · have h3 : (params r).ts ((step r i / 4 : Nat) : Int) + 2 * (params r).Δ ≤ r.2.cutTime i := (e1 _).symm.le.trans ((time_mono (by omega)).trans hlo)
      exact .inl ((congrArg heads (by unfold slotAt; omega : slotAt (step r i) = step r i / 4)).trans (ite_eq_left h3).symm)
    rcases hs : step r i / 4 with _ | s
    · refine .inr ⟨rfl, ?_⟩
      rw [empty hs] at hX
      rcases hX.1 with h3 | ⟨_, ⟨M, hM, -⟩, -⟩
      · rw [h3]; rfl
      · exact (hM.elim (fun h => h.elim id id) id).elim
    · have h3 : ¬ (params r).ts ((s + 1 : Nat) : Int) + 2 * (params r).Δ ≤ r.2.cutTime i := not_le.2 ((hlt.trans_le (time_mono (by omega))).trans_eq (e1 _))
      exact .inl ((congrArg heads (by unfold slotAt; omega : slotAt (step r i) = s)).trans ((views_proposer (sp := params r) _ _ (hslot.trans hs)).symm.trans (ite_eq_right h3).symm))
  obtain ⟨H, hH, -, tie, h2⟩ := output_head (sp := params r) (t := r.2.cutTime i) (k := step r i / 4) (D := (cutAt r v i).ac.headView (cutAt r v i).fg.toFrame (slotAt (step r i)) ⊤) S hslot (fun C hC => hslot ▸ g.now hC.1) hX' hXi eX hD vS
  refine ⟨tie, ?_⟩
  have e2 : headThen r v i = H := by
    rw [← spot_node H, hH]
    unfold headThen
    dsimp only
    rw [hclk]
    rfl
  rw [e2]
  exact h2

end Consensus.Layers.Slots.EpbsRun
end
