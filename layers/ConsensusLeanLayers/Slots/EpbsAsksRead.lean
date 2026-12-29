module
public import ConsensusLeanLayers.Slots.EpbsAsks
public import ConsensusLeanLayers.Slots.EpbsHealthy
import ConsensusLeanLayers.Slots.EpbsEngine
import ConsensusLeanLayers.Slots.EpbsHeadsAt
import ConsensusLeanLayers.Slots.EpbsHeard
import ConsensusLeanLayers.Slots.EpbsLooks
import ConsensusLeanLayers.Slots.EpbsWrites
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # After each event today's ePBS nodes are as the level says

`asksRead` proves `AsksRead`: the moments of the engine (`moments`) fit the level, and whoever is
asked shows the same in both. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules
open Optimistic (Moments)

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V] [Ordered r]

/-! ## The record -/

section
variable {W B T : Type} [PartialOrder B] [OrderBot B] {M : Moments W B T} {q : Chain.Quick W B} {R : Chain.Run W B} {P : Chain.Parts W B} {v : W} {m : T}

open Classical in
private theorem record_late' (h : ¬ M.time m % 4 < 2) : M.record q R P v m = R.record P v (slotAt (M.time m)) (q.renews R) := by
  unfold Moments.record
  exact ite_eq_right h

open Classical in
private theorem record_soon (h : M.time m % 4 < 2) : M.record q R P v m = (M.writes q v m).foldl (fun E w =>
    if w.block ≤ E ∧ InTree (R.has v (4 * (M.time m / 4) + 2)) w.limits.root E then E else w.block) (R.record P v (slotAt (M.time m)) (q.renews R)) := by
  unfold Moments.record
  exact ite_eq_left h
end

omit [DecidableEq V] [Nonempty V] [Fintype V] [Ordered r] in
/-- Leaving out others changes no record. -/
private theorem record_others {W B : Type} [PartialOrder B] [OrderBot B] {R : Chain.Run W B} {o : Nat → Set W} {P P' : Chain.Parts W B} (hP : P.vetoes { R with others := o } = P'.vetoes R) (hr : P.root = P'.root) (early : W → Nat → Nat → B → B) (v : W) :
    ∀ s, ({ R with others := o } : Chain.Run W B).record P v s early = R.record P' v s early := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold Chain.Run.record
    rw [ih, hP, hr]

omit [DecidableEq V] [Nonempty V] [Fintype V] [Ordered r] in
private theorem vetoes_others {W B : Type} [PartialOrder B] [OrderBot B] {R : Chain.Run W B} {o : Nat → Set W} {c : Chain.Count W B} {Λ : Locks W B} {Φ : W → (time : Nat) → Framed.Limits B} {e : Fresh B} {q : Chain.Quick W B} {b : Chain.Ballot W B} :
    (c.withQuick Λ Φ e q b).vetoes { R with others := o } = (c.withQuick Λ Φ e q b).vetoes R := by
  funext v s
  unfold Count.withQuick
  dsimp only
  rw [stock_others]
  rfl

private theorem heard_record (c W η : Time) (v : V) (s : Nat) : (heardRun r c W η).record (parts r c W η) v s ((quick r).renews (heardRun r c W η)) = (run r c W η).record (level r c W η) v s ((quick r).renews (run r c W η)) := by
  refine record_others (P := parts r c W η) (P' := level r c W η) ?_ rfl _ v s
  have e : (parts r c W η).vetoes (heardRun r c W η) = (parts r c W η).vetoes (run r c W η) := vetoes_others
  exact e.trans rfl

private theorem recorded_in {has S : Set (Spot r)} : ∀ (ws : List (Write V (Spot r))) {E : Spot r}, E ∈ S → (∀ w ∈ ws, w.block ∈ S) → recorded r has E ws ∈ S := by
  intro ws
  induction ws with
  | nil => exact fun h _ => h
  | cons w ws ih =>
    intro E hE h
    refine ih ?_ fun w' h' => h w' (List.mem_cons_of_mem _ h')
    unfold renewed
    dsimp only
    split
    exacts [hE, h w List.mem_cons_self]

section
variable {c W η : Time} {f : Finality.Record V (Spot r)} {H : Set V} (R : TodayEpbsQuick.Runs ep.k ep.c (committee r c W η) slot Slots.Name.root (run r c W η) (mail r) f justified (knows r) H (quick r))
include R

/-- **Who is asked has the record of the level**, and has the place itself. -/
theorem asked_record (hc : Faithful r) {v : V} {i : Nat} (h : (display r).reads v i) :
    (moments r).record (quick r) (heardRun r c W η) (parts r c W η) v i = spot r (cutAt r v i).ac.latestConfirmed ∧ spot r (cutAt r v i).ac.latestConfirmed ∈ (cutAt r v i).has := by
  have hv := hc.exec
  have hi := h.1
  obtain ⟨hlo, hlt⟩ := step_time hv hi
  have early : ∀ {T : Nat}, T ≤ step r i → (run r c W η).has v T ⊆ (cutAt r v i).has := fun hT => (later_step hv v hi ((time_mono hT).trans hlo)).has
  have hT : (moments r).time i = step r i := rfl
  by_cases h4 : step r i < 4
  · -- slot 0
    have e1 : spot r (cutAt r v i).ac.latestConfirmed = ⊥ := (congrArg (spot r) (record_first hc v i (before_cut hv hi (hlt.trans_le (time_mono (by omega)))))).trans rfl
    rw [e1]
    refine ⟨?_, early (Nat.zero_le _) (R.chain.tied.genesis v _)⟩
    have e2 : slotAt (step r i) = 0 := by unfold slotAt; omega
    by_cases h2 : step r i % 4 < 2
    · have e3 : (moments r).writes (quick r) v i = [] := by
        rw [writes_is hc v hi (s := 0) (by omega), List.append_eq_nil_iff]
        exact ⟨List.prefix_nil.1 (quick_start (r := r) v 1 ▸ done_quick hv v 0 1 i), List.prefix_nil.1 (quick_start (r := r) v 2 ▸ done_quick hv v 0 2 i)⟩
      rw [record_soon h2, e3, hT, e2]
      rfl
    · rw [record_late' h2, hT, e2]
      rfl
  obtain ⟨s, hs⟩ : ∃ s, step r i / 4 = s + 1 := ⟨step r i / 4 - 1, by omega⟩
  have h0 : 0 < step r i := by omega
  by_cases h2 : step r i % 4 < 2
  · have e2 : slotAt (step r i) = s := by unfold slotAt; omega
    obtain ⟨e3, e4⟩ := record_start R hc v s
    have a := (asked_ticked hv h h0 (T := 4 * (s + 1)) (by omega)).1
    have b := before_cut hv (T := 4 * s + 6) hi (hlt.trans_le (time_mono (by omega)))
    have block : ∀ {T : Nat} {y : Node}, T % 4 ≠ 1 → spot r y ∈ (run r c W η).has v T → ∃ B ∈ (Reads.atCut r v (cut r T)).node.fg.tree, B.root = y.root := fun {T y} hT h => by
      change spot r y ∈ (EpbsRun.at r v T).has at h
      rw [at_eq hT] at h
      obtain ⟨A, hA, e, -⟩ := h
      exact ⟨A, hA, e⟩
    have key := (record_until hc (v := v) (s := s) (has := (run r c W η).has v (4 * (s + 1) + 2)) (quick_has R hc) (by rw [e3]; exact R.chain.chain.stores v _ _ (by omega) e4)
      (block (by omega) (by rw [e3]; exact R.chain.chain.stores v _ _ (by omega) e4)) a b).2.2.2
    rw [e3] at key
    change spot r (cutAt r v i).ac.latestConfirmed = _ at key
    rw [key]
    constructor
    · rw [record_soon h2, writes_is hc v hi hs, hT, e2, hs, heard_record]
      rfl
    · refine recorded_in _ (early (by omega) e4) fun w hw => ?_
      exact (List.mem_append.1 hw).elim (done_has R hc) (done_has R hc)
  · have e2 : slotAt (step r i) = s + 1 := by unfold slotAt; omega
    obtain ⟨e3, e4⟩ := record_start R hc v (s + 1)
    obtain ⟨a, d⟩ := asked_ticked hv h h0 (T := 4 * s + 6) (by omega)
    have b := before_cut hv (T := 4 * (s + 1 + 1)) hi (hlt.trans_le (time_mono (by omega)))
    have e5 := record_late hc a b le_rfl fun l h1 _ => d l h1
    rw [e5] at e3
    change spot r (cutAt r v i).ac.latestConfirmed = _ at e3
    rw [e3]
    refine ⟨?_, early (by omega) e4⟩
    rw [record_late' h2, hT, e2, heard_record]

/-- **So it shows the same**, in the engine and in the level. -/
theorem asked_shows (hc : Faithful r) {v : V} {i : Nat} (h : (display r).reads v i) (C : Spot r) :
    ((moments r).display (quick r) (heardRun r c W η) (parts r c W η) (headThen r)).Shows v i C ↔ (display r).Shows v i C := by
  obtain ⟨h1, h2⟩ := asked_record R hc h
  have h3 : spot r (cutAt r v i).ac.latestConfirmed ∈ (display r).has v i := let ⟨A, hA, e, _⟩ := h2; ⟨A, hA, e⟩
  refine and_congr_left fun _ => ?_
  have e : ((moments r).display (quick r) (heardRun r c W η) (parts r c W η) (headThen r)).kept v i = (display r).kept v i := by
    change orRoot (cutAt r v i).has (cutAt r v i).root ((moments r).record (quick r) (heardRun r c W η) (parts r c W η) v i) = orRoot ((display r).has v i) (cutAt r v i).root (spot r (cutAt r v i).ac.latestConfirmed)
    rw [h1]
    unfold orRoot
    by_cases h4 : (cutAt r v i).root ≤ spot r (cutAt r v i).ac.latestConfirmed
    · rw [ite_eq_left ⟨h2, h4⟩, ite_eq_left ⟨h3, h4⟩]
    · rw [ite_eq_right fun h => h4 h.2, ite_eq_right fun h => h4 h.2]
  rw [e]
end

/-- **The moments of the engine**, with its heads, are moments of the level, also in a record with other votes. -/
theorem engine_asks (hc : Faithful r) (ho : (honest r).Nonempty) {c W η : Time} (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) {f : Finality.Record V (Spot r)} {H : Set V}
    (R : TodayEpbsQuick.Runs ep.k ep.c (committee r c W η) slot Slots.Name.root (run r c W η) (mail r) f justified (knows r) H (quick r)) {L F : Spot r → Set (V × Nat × Spot r)} :
    TodayEpbsQuick.Asks ep.k ep.c (committee r c W η) slot Slots.Name.root (heardRun r c W η) (mail r) { record r with leaving := L, finalizing := F } justified (knows r) (quick r) (moments r) (headThen r) :=
  { moments_fit hc hW hη ho R with
    fits := fun v i _ x X hX hh => moments_fits hc ho v i x X hX hh
    heads := fun _ _ h => asked_head hc c W η h }

omit [Ordered r] in
variable (r) in
/-- **After each event today's nodes are as the level says.** -/
theorem asksRead : AsksRead r := by
  intro _ c W η hc hW hη hn
  obtain ⟨_, R, -⟩ := engineRuns r c W η hc hW hη hn
  exact ⟨moments r, headThen r, engine_asks hc (honest_nonempty hn) hW hη R, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun v i h C => asked_shows R hc.toFaithful h C⟩

omit [Ordered r] in
/-- info: 'Consensus.Layers.Slots.EpbsRun.asksRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms asksRead

end Consensus.Layers.Slots.EpbsRun
end
