module
public import ConsensusLeanTest.Layers.Check.NodesRead

public section

/-! # The record of a node that confirms early

Not part of the design and not measured.

The record at a moment (`memo`) is genesis or a block that the node confirmed (`rec_from`). A part
of it stays through every call and count that is not against it (`rec_keep`). Two delays into a slot
it is the record on paper (`rec_paper`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic.Link

open Chain Finality Framed Node TodayCalls

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B}
  {r : TodayCalls.Run (nodes k c committee x)}

/-- The record of a node at a moment. -/
noncomputable abbrev memo (r : TodayCalls.Run (nodes k c committee x)) (v : V) (t i : Nat) : B := recordIn r v t (record r v t) i

omit [Finite V] in
theorem recordIn_succ (v : V) (t : Nat) (E : B) (i : Nat) : confirmed r v t i = none ∧ recordIn r v t E (i + 1) = recordIn r v t E i ∨
    ∃ w, confirmed r v t i = some w ∧ recordIn r v t E (i + 1) = renewed (r.within v t (i + 1)).known (recordIn r v t E i) w.block := by
  change _ ∧ (match confirmed r v t i with | none => _ | some w => _) = _ ∨ _
  rcases h : confirmed r v t i with _ | w
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨w, rfl, ?_⟩
    change (match confirmed r v t i with | none => _ | some w => _) = _
    rw [h]
omit [Finite V] in
theorem renewed_cases {K : Known B} {E C : B} : renewed K E C = E ∧ C ≤ E ∨ renewed K E C = C ∧ ¬ (C ≤ E ∧ InTree K.chains K.root E) := by
  unfold renewed
  split
  · next h => exact Or.inl ⟨rfl, h.1⟩
  · next h => exact Or.inr ⟨rfl, h⟩
omit [Finite V] in
theorem renewed_keeps {K : Known B} {E C R : B} (hE : E ∈ K.chains) (hC : C ≤ E) (hr : K.root ≤ C) (one : OneChain C R) : C ≤ renewed K E R := by
  rcases renewed_cases (K := K) (E := E) (C := R) with ⟨e, -⟩ | ⟨e, h⟩ <;> rw [e]
  · exact hC
  · exact one.resolve_right fun h1 => h ⟨h1.trans hC, hE, hr.trans hC⟩
omit [Finite V] in
theorem renewed_gets {K : Known B} {E R : B} : R ≤ renewed K E R := by
  rcases renewed_cases (K := K) (E := E) (C := R) with ⟨e, h⟩ | ⟨e, -⟩ <;> rw [e]
  exact h

section
variable {v : V} {t : Nat}

omit [Finite V] in
/-- When a node does not count, its record stays. -/
theorem record_idle (h : ¬ (r.up v (t + 1) ∧ (t + 1) % 4 = 2 ∧ (r.state v (t + 1)).Joined (t + 1))) : record r v (t + 1) = memo r v t (len r v t) := by
  classical
  change (if _ then _ else _) = _
  exact ite_eq_right h
omit [Finite V] in
theorem record_none (h : (r.state v (t + 1)).result = none) : record r v (t + 1) = memo r v t (len r v t) := by
  classical
  change (if _ then (match (r.state v (t + 1)).result with | none => _ | some R => _) else _) = _
  rw [h]; exact ite_self _
omit [Finite V] in
theorem record_some {R : B} (hc : r.up v (t + 1) ∧ (t + 1) % 4 = 2 ∧ (r.state v (t + 1)).Joined (t + 1)) (h : (r.state v (t + 1)).result = some R) :
    ((r.state v (t + 1)).Confirms ((t + 1) / 4 - 1) R → record r v (t + 1) = renewed (r.state v (t + 1)).known (memo r v t (len r v t)) R) ∧
      (¬ (r.state v (t + 1)).Confirms ((t + 1) / 4 - 1) R → record r v (t + 1) = memo r v t (len r v t)) := by
  classical
  have e0 : record r v (t + 1) = match (r.state v (t + 1)).result with
      | none => memo r v t (len r v t)
      | some R => if (r.state v (t + 1)).Confirms ((t + 1) / 4 - 1) R then renewed (r.state v (t + 1)).known (memo r v t (len r v t)) R else memo r v t (len r v t) := ite_eq_left hc
  rw [h] at e0
  exact ⟨fun h => e0.trans (ite_eq_left h), fun h => e0.trans (ite_eq_right h)⟩
end

/-- What a count makes of the record. -/
theorem record_succ (hf : r.Follows) (v : V) (t : Nat) : record r v (t + 1) = memo r v t (len r v t) ∨
    ∃ s R, t + 1 = 4 * s + 6 ∧ v ∈ r.upTo s 6 ∧ r.paper.result v s = some R ∧ r.outcome.confirms v s R ∧ record r v (t + 1) = renewed (r.state v (t + 1)).known (memo r v t (len r v t)) R := by
  by_cases hc : r.up v (t + 1) ∧ (t + 1) % 4 = 2 ∧ (r.state v (t + 1)).Joined (t + 1)
  swap; · exact Or.inl (record_idle hc)
  rcases hR : (r.state v (t + 1)).result with _ | R
  · exact Or.inl (record_none hR)
  by_cases hC : (r.state v (t + 1)).Confirms ((t + 1) / 4 - 1) R
  swap; · exact Or.inl ((record_some hc hR).2 hC)
  have e := (record_some hc hR).1 hC
  obtain ⟨hu, h2, hj⟩ := hc
  have hj' : (r.within v t (len r v t)).Joined (t + 1) := ⟨hj.1, by have := hj.2; rwa [(succ_view (r := r) v t).2.2.2] at this⟩
  have hv := joined_up hf hu hj'
  obtain ⟨s, hs⟩ : ∃ s, t + 1 = 4 * s + 6 := ⟨(t + 1) / 4 - 1, by have := hj.1; omega⟩
  rw [show (t + 1) / 4 - 1 = s by omega, show t + 1 - 4 * s = 6 by omega] at hv
  rw [show (t + 1) / 4 - 1 = s by omega] at hC
  exact Or.inr ⟨s, R, hs, hv, by rw [(result_eq hf hv).1, ← hs]; exact hR, ⟨hv, by rw [← hs]; exact hC⟩, e⟩

namespace Sure
variable {life g h lo : Nat} (D : Sure r life g h lo)
include D

theorem record_succ (v : V) (t : Nat) : record r v (t + 1) = memo r v t (len r v t) ∨
    ∃ s R, t + 1 = 4 * s + 6 ∧ v ∈ r.upTo s 6 ∧ r.paper.result v s = some R ∧ r.outcome.confirms v s R ∧ record r v (t + 1) = renewed (r.state v (t + 1)).known (memo r v t (len r v t)) R :=
  Link.record_succ D.follows v t

theorem result_mem {v : V} {s : Nat} {R : B} (hR : r.paper.result v s = some R) : R ∈ (r.state v (4 * s + 6)).known.chains := by
  have h1 := (result_in D.rounds.given D.rounds.notes hR).1
  have h2 := (at_later D.follows v (by omega : 4 * s + 2 ≤ 4 * s + 6)).2.1 h1
  rwa [at_id (by omega)] at h2

/-- What a node confirms, it has at the count of the slot. -/
theorem confirms_in {v : V} {s : Nat} {C : B} (h : r.outcome.confirms v s C) : C ∈ (r.state v (4 * s + 6)).known.chains := by
  have hs := (fine (r := r) v (4 * s + 6)).1.sane
  rcases h.2 with ⟨R, h1, h2, -⟩ | ⟨-, h1⟩
  · exact hs.below _ (D.result_mem ((result_eq D.follows h.1).1.trans h1)) C h2
  · refine hs.below _ ?_ C h1
    rcases hs.root with h2 | ⟨b, hb, e, h2⟩
    · rw [h2]; exact hs.genesis
    · exact hs.below b hb _ (D.valid.rules.finalize b e _ h2).2.2.1
theorem written_in {v : V} {s : Nat} {w : Write V B} (hw : w ∈ (writes r).all v s) : w.block ∈ (r.state v (4 * s + 6)).known.chains := by
  obtain ⟨t₀, i₀, h1, h2, h3⟩ := all_from hw
  exact (later_moment (r := r) (v := v) (Or.inl (by omega) : t₀ < 4 * s + 6 ∨ 4 * s + 6 = t₀ ∧ i₀ + 1 ≤ 0)).1 (D.confirmer_has h3)

/-- **A node has its record.** -/
theorem rec_mem (v : V) (t i : Nat) : memo r v t i ∈ (r.within v t i).known.chains := by
  refine moments (n := len r v) (t₀ := 0) (i₀ := 0) (Q := fun t i => memo r v t i ∈ (r.within v t i).known.chains) ((fine (r := r) v 0).1.sane).genesis (fun t i _ hi ih => ?_) (fun t i hi ih => ?_) (fun t i hi ih => ?_) (fun t _ ih => ?_) t i (by omega)
  · have hg := (later_moment (r := r) (v := v) (Or.inr ⟨rfl, i.le_succ⟩ : t < t ∨ t = t ∧ i ≤ i + 1)).1 ih
    rcases recordIn_succ (r := r) v t (record r v t) i with ⟨-, e⟩ | ⟨w, hw, e⟩
    · change recordIn r v t _ (i + 1) ∈ _; rw [e]; exact hg
    · change recordIn r v t _ (i + 1) ∈ _; rw [e]
      rcases renewed_cases (K := (r.within v t (i + 1)).known) (E := memo r v t i) (C := w.block) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact hg
      · exact D.confirmer_has hw
  · rcases recordIn_succ (r := r) v t (record r v t) i with ⟨-, e⟩ | ⟨w, hw, -⟩
    · change recordIn r v t _ (i + 1) ∈ _; rw [e, within_len (hi.trans i.le_succ), ← within_len hi]; exact ih
    · exact absurd (confirmed_lt hw) (by omega)
  · have e : ∀ i ≥ len r v t, memo r v t i = memo r v t (len r v t) := fun i hi => by
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hi ih => exact ((recordIn_succ (r := r) v t (record r v t) i).resolve_right fun ⟨w, hw, _⟩ => absurd (confirmed_lt hw) (by omega)).2.trans ih
    rw [e i hi, within_len hi] at ih; exact ih
  · have hg := (later_moment (r := r) (v := v) (Or.inl t.lt_succ_self : t < t + 1 ∨ t + 1 = t ∧ len r v t ≤ 0)).1 ih
    change record r v (t + 1) ∈ _
    rcases D.record_succ v t with e | ⟨s, R, hs, -, hR, -, e⟩ <;> rw [e]
    · exact hg
    · rcases renewed_cases (K := (r.state v (t + 1)).known) (E := memo r v t (len r v t)) (C := R) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact hg
      · have := D.result_mem hR
        rw [← hs] at this; exact this

omit D in
omit [Finite V] in
/-- After its last call in a step the record stays until the node acts. -/
theorem rec_full {v : V} {t i : Nat} (hi : len r v t ≤ i) : memo r v t i = memo r v t (len r v t) := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact ((recordIn_succ (r := r) v t (record r v t) i).resolve_right fun ⟨w, hw, _⟩ => absurd (confirmed_lt hw) (by omega)).2.trans ih

/-- **Where a record comes from**: it is genesis, or the result of a count that the node confirmed, or an early confirmation. -/
theorem rec_from (v : V) (t i : Nat) : memo r v t i = ⊥ ∨ (∃ s, 4 * s + 6 ≤ t ∧ r.outcome.confirms v s (memo r v t i)) ∨
    ∃ t' i' w, confirmed r v t' i' = some w ∧ (t' < t ∨ t = t' ∧ i' + 1 ≤ i) ∧ memo r v t i = w.block := by
  have mono : ∀ {E t i t' i'}, (t < t' ∨ t' = t ∧ i ≤ i') → (E = ⊥ ∨ (∃ s, 4 * s + 6 ≤ t ∧ r.outcome.confirms v s E) ∨ ∃ t'' i'' w, confirmed r v t'' i'' = some w ∧ (t'' < t ∨ t = t'' ∧ i'' + 1 ≤ i) ∧ E = w.block) →
      (E = ⊥ ∨ (∃ s, 4 * s + 6 ≤ t' ∧ r.outcome.confirms v s E) ∨ ∃ t'' i'' w, confirmed r v t'' i'' = some w ∧ (t'' < t' ∨ t' = t'' ∧ i'' + 1 ≤ i') ∧ E = w.block) := fun h h' =>
    h'.imp id (Or.imp (fun ⟨s, h1, h2⟩ => ⟨s, by omega, h2⟩) fun ⟨a, b, w, h1, h2, h3⟩ => ⟨a, b, w, h1, by omega, h3⟩)
  refine moments (n := len r v) (t₀ := 0) (i₀ := 0) (Q := fun t i => memo r v t i = ⊥ ∨ (∃ s, 4 * s + 6 ≤ t ∧ r.outcome.confirms v s (memo r v t i)) ∨
    ∃ t' i' w, confirmed r v t' i' = some w ∧ (t' < t ∨ t = t' ∧ i' + 1 ≤ i) ∧ memo r v t i = w.block) (Or.inl rfl) (fun t i _ hi ih => ?_) (fun t i hi ih => ?_) (fun t i hi ih => ?_) (fun t _ ih => ?_) t i (by omega)
  · have ih := mono (t' := t) (i' := i + 1) (Or.inr ⟨rfl, i.le_succ⟩) ih
    rcases recordIn_succ (r := r) v t (record r v t) i with ⟨-, e⟩ | ⟨w, hw, e⟩
    · rw [show memo r v t (i + 1) = memo r v t i from e]; exact ih
    · rcases renewed_cases (K := (r.within v t (i + 1)).known) (E := memo r v t i) (C := w.block) with ⟨e', -⟩ | ⟨e', -⟩
      · rw [show memo r v t (i + 1) = memo r v t i from e.trans e']; exact ih
      · exact Or.inr (Or.inr ⟨t, i, w, hw, Or.inr ⟨rfl, le_rfl⟩, e.trans e'⟩)
  · rw [rec_full (hi.trans i.le_succ), ← rec_full hi]; exact mono (Or.inr ⟨rfl, i.le_succ⟩) ih
  · -- a call after the last one confirms nothing
    rw [rec_full hi] at ih
    exact ih.imp id (Or.imp id fun ⟨a, b, w, h1, h2, h3⟩ => ⟨a, b, w, h1, by
      have := confirmed_lt h1
      rcases h2 with h2 | ⟨h2, h2'⟩
      · exact Or.inl h2
      · subst h2; exact Or.inr ⟨rfl, this⟩, h3⟩)
  · have ih := mono (t' := t + 1) (i' := 0) (Or.inl t.lt_succ_self) ih
    rcases D.record_succ v t with e | ⟨s, R, hs, -, -, hC, e⟩
    · rw [show memo r v (t + 1) 0 = _ from e]; exact ih
    · rcases renewed_cases (K := (r.state v (t + 1)).known) (E := memo r v t (len r v t)) (C := R) with ⟨e', -⟩ | ⟨e', -⟩
      · rw [show memo r v (t + 1) 0 = _ from e.trans e']; exact ih
      · rw [show memo r v (t + 1) 0 = _ from e.trans e']; exact Or.inr (Or.inl ⟨s, hs.ge, hC⟩)

/-- **A part of the record stays**, if neither the root is against it nor anything that the node confirms from then on. -/
theorem rec_keep {v : V} {C : B} {t₀ i₀ : Nat} (h0 : C ≤ memo r v t₀ i₀) : ∀ t i, (t₀ < t ∨ t = t₀ ∧ i₀ ≤ i) → (r.within v t i).known.root ≤ C →
    (∀ t' i' w, confirmed r v t' i' = some w → (t₀ < t' ∨ t' = t₀ ∧ i₀ ≤ i') → t' ≤ t → OneChain C w.block) → (∀ s R, t₀ < 4 * s + 6 → 4 * s + 6 ≤ t → r.outcome.confirms v s R → OneChain C R) →
      C ≤ memo r v t i := by
  have down : ∀ {t i t' i'}, (t < t' ∨ t' = t ∧ i ≤ i') → (r.within v t' i').known.root ≤ C → (r.within v t i).known.root ≤ C := fun h1 h2 => (later_moment (r := r) (v := v) h1).2.trans h2
  refine moments (n := len r v) (Q := fun t i => (r.within v t i).known.root ≤ C → (∀ t' i' w, confirmed r v t' i' = some w → (t₀ < t' ∨ t' = t₀ ∧ i₀ ≤ i') → t' ≤ t → OneChain C w.block) →
    (∀ s R, t₀ < 4 * s + 6 → 4 * s + 6 ≤ t → r.outcome.confirms v s R → OneChain C R) → C ≤ memo r v t i) (fun _ _ _ => h0) (fun t i hlt hi ih h1 h2 h3 => ?_) (fun t i hi ih h1 h2 h3 => ?_) (fun t i hi ih h1 h2 h3 => ?_) fun t ht ih h1 h2 h3 => ?_
  · have hle : t < t ∨ t = t ∧ i ≤ i + 1 := Or.inr ⟨rfl, i.le_succ⟩
    have ih := ih (down hle h1) h2 h3
    rcases recordIn_succ (r := r) v t (record r v t) i with ⟨-, e⟩ | ⟨w, hw, e⟩
    · exact ih.trans e.ge
    · exact (renewed_keeps ((later_moment (r := r) (v := v) hle).1 (D.rec_mem v t i)) ih h1 (h2 t i w hw hlt le_rfl)).trans e.ge
  · rw [rec_full (hi.trans i.le_succ), ← rec_full hi]
    exact ih (down (Or.inr ⟨rfl, i.le_succ⟩) h1) h2 h3
  · rw [← rec_full hi]
    exact ih (by rw [within_len hi]; exact h1) h2 h3
  · have hle : t < t + 1 ∨ t + 1 = t ∧ len r v t ≤ 0 := Or.inl t.lt_succ_self
    have ih := ih (down hle h1) (fun t' i' w hw a b => h2 t' i' w hw a (by omega)) fun s R a b => h3 s R a (by omega)
    rcases D.record_succ v t with e | ⟨s, R, hs, -, -, hC, e⟩
    · exact ih.trans e.ge
    · exact (renewed_keeps ((later_moment (r := r) (v := v) hle).1 (D.rec_mem v t _)) ih h1 (h3 s R (by omega) hs.ge hC)).trans e.ge

/-! ## The record on paper -/

omit D in
omit [Finite V] in
/-- All that a node confirms early in a slot. -/
theorem all_seg (v : V) (s : Nat) : (writes r).all v s = seg r v (4 * s) 0 (len r v (4 * s)) ++ seg r v (4 * s + 1) 0 (len r v (4 * s + 1)) := by
  unfold Quick.all writes
  dsimp only
  rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl, ← List.append_assoc, ← List.filterMap_append, List.take_append_drop]
  rfl

/-- The calls of a step renew the record as on paper. -/
theorem seg_renews (v : V) (t : Nat) {T : Nat} (hT : (r.at v T).known.chains ⊇ (r.within v t (len r v t)).known.chains) : ∀ i ≤ len r v t,
    memo r v t i = renews (r.paper.has v T) (seg r v t 0 i) (record r v t) := by
  intro i
  induction i with
  | zero => intro _; rw [seg_self]; rfl
  | succ i ih =>
    intro hi
    have ih := ih (by omega)
    rw [seg_succ (Nat.zero_le i)]
    unfold renews at ih ⊢
    rw [List.foldl_append, ← ih]
    rcases recordIn_succ (r := r) v t (record r v t) i with ⟨e1, e⟩ | ⟨w, hw, e⟩
    · rw [e1]; exact e
    · rw [hw]
      refine e.trans ?_
      have m1 := (later_moment (r := r) (v := v) (Or.inr ⟨rfl, i.le_succ⟩ : t < t ∨ t = t ∧ i ≤ i + 1)).1 (D.rec_mem v t i)
      have m2 := hT ((later_moment (r := r) (v := v) (Or.inr ⟨rfl, hi⟩ : t < t ∨ t = t ∧ i + 1 ≤ len r v t)).1 m1)
      change renewed _ _ _ = renew _ _ _ _
      unfold renewed renew
      have hr : w.limits.root = (r.within v t (i + 1)).known.root := by rw [(confirmed_is hw).2.2.2.1]; rfl
      rw [hr]
      by_cases hc : w.block ≤ memo r v t i ∧ (r.within v t (i + 1)).known.root ≤ memo r v t i
      · rw [ite_eq_left ⟨hc.1, m1, hc.2⟩]; exact (ite_eq_left ⟨hc.1, m2, hc.2⟩).symm
      · rw [ite_eq_right fun h => hc ⟨h.1, h.2.2⟩]; exact (ite_eq_right fun h => hc ⟨h.1, h.2.2⟩).symm

/-- Outside the first two delays of a slot nothing is confirmed early. -/
theorem quiet_record {v : V} {t : Nat} (ht : t % 4 = 2 ∨ t % 4 = 3 ∨ t < 2) : record r v (t + 1) = record r v t ∨ (t + 1) % 4 = 2 ∧ t < 2 := by
  have e : ∀ i, memo r v t i = record r v t := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => exact ((recordIn_succ (r := r) v t (record r v t) i).resolve_right fun ⟨w, hw, _⟩ => by have := confirmed_time hw; omega).2.trans ih
  rcases D.record_succ v t with h | ⟨s, R, hs, -⟩
  · exact Or.inl (h.trans (e _))
  · omega

/-- **Two delays into a slot the record is the one on paper.** -/
theorem rec_paper (v : V) : ∀ s, record r v (4 * s + 2) = r.paper.record (Pq r) v s ((writes r).renews r.paper) := by
  classical
  have start : ∀ t ≤ 2, record r v t = ⊥ := fun t ht => by
    induction t with
    | zero => rfl
    | succ t ih =>
      rcases D.record_succ v t with h | ⟨s, R, hs, -⟩
      · refine h.trans ?_
        have e : ∀ i, memo r v t i = record r v t := fun i => by
          induction i with
          | zero => rfl
          | succ i ih => exact ((recordIn_succ (r := r) v t (record r v t) i).resolve_right fun ⟨w, hw, _⟩ => by have := confirmed_time hw; omega).2.trans ih
        exact (e _).trans (ih (by omega))
      · omega
  intro s
  induction s with
  | zero => exact start 2 le_rfl
  | succ s ih =>
    -- until the slot begins
    have e4 : record r v (4 * s + 4) = record r v (4 * s + 2) :=
      ((D.quiet_record (v := v) (t := 4 * s + 3) (by omega)).resolve_right fun h => by omega).trans ((D.quiet_record (v := v) (t := 4 * s + 2) (by omega)).resolve_right fun h => by omega)
    -- its early confirmations
    have h6 : r.at v (4 * (s + 1) + 2) = r.state v (4 * s + 6) := by rw [at_id (by omega)]; rfl
    have hT : ∀ t ≤ 4 * s + 5, (r.at v (4 * (s + 1) + 2)).known.chains ⊇ (r.within v t (len r v t)).known.chains := fun t ht => by
      rw [h6]; exact (later_moment (r := r) (v := v) (Or.inl (by omega) : t < 4 * s + 6 ∨ 4 * s + 6 = t ∧ len r v t ≤ 0)).1
    have e5 : record r v (4 * s + 5) = memo r v (4 * s + 4) (len r v (4 * s + 4)) := (D.record_succ v (4 * s + 4)).resolve_right fun ⟨s', _, hs', _⟩ => by omega
    have eE : memo r v (4 * s + 5) (len r v (4 * s + 5)) = (writes r).renews r.paper v (s + 1) 2 (r.paper.record (Pq r) v s ((writes r).renews r.paper)) := by
      have h1 := D.seg_renews v (4 * s + 4) (hT _ (by omega)) _ le_rfl
      have h2 := D.seg_renews v (4 * s + 5) (hT _ le_rfl) _ le_rfl
      rw [h2, e5, h1, e4, ih]
      change _ = renews (r.paper.has v (4 * (s + 1) + 2)) ((writes r).all v (s + 1)) _
      rw [all_seg]
      exact List.foldl_append.symm
    change record r v (4 * s + 5 + 1) = _
    set E := (writes r).renews r.paper v (s + 1) 2 (r.paper.record (Pq r) v s ((writes r).renews r.paper))
    have hE : E ∈ (r.state v (4 * s + 6)).known.chains := by
      rw [← eE]; exact (later_moment (r := r) (v := v) (Or.inl (by omega) : 4 * s + 5 < 4 * s + 6 ∨ 4 * s + 6 = 4 * s + 5 ∧ len r v (4 * s + 5) ≤ 0)).1 (D.rec_mem v (4 * s + 5) _)
    have eP : r.paper.record (Pq r) v (s + 1) ((writes r).renews r.paper) = match r.paper.result v s with
        | none => E
        | some R => if (∃ X ∈ (Pq r).vetoes r.paper v s, ¬ OneChain R X) ∨ R ≤ E ∧ InTree (r.paper.has v (4 * s + 6)) ((Pq r).root v (4 * s + 6)) E then E else R := rfl
    have hat : r.at v (4 * s + 6) = r.state v (4 * s + 6) := at_id (by omega)
    have veto : ∀ {R}, r.paper.result v s = some R → (r.outcome.confirms v s R ↔ ¬ ∃ X ∈ (Pq r).vetoes r.paper v s, ¬ OneChain R X) := fun {R} hR => by
      rw [confirms_iff D.follows D.two.1 D.two.2 D.valid.rules.tree]
      push Not
      exact ⟨fun h => h.2, fun h => ⟨⟨R, Or.inl hR, le_rfl⟩, h⟩⟩
    rw [eP]
    rcases hres : r.paper.result v s with _ | R
    · refine ((D.record_succ v (4 * s + 5)).resolve_right ?_).trans eE
      rintro ⟨s', R', hs', -, h1, -⟩
      obtain rfl : s' = s := by omega
      rw [hres] at h1; cases h1
    dsimp only
    by_cases hv : r.outcome.confirms v s R
    · have hn := (veto hres).1 hv
      have e6 : record r v (4 * s + 5 + 1) = renewed (r.state v (4 * s + 6)).known E R := by
        have hu : v ∈ r.upTo s 6 := hv.1
        change (if _ then _ else _) = _
        have hj := up_joined D.follows (t := 4 * s + 5) (s := s) (d := 6) rfl (by omega) (by omega) hu
        have hj : (r.state v (4 * s + 6)).Joined (4 * s + 6) := ⟨hj.1, by rw [(succ_view (r := r) v (4 * s + 5)).2.2.2]; exact hj.2⟩
        refine (ite_eq_left ⟨hu.1 _ (by omega) le_rfl, by omega, hj⟩).trans ?_
        have e : (r.state v (4 * s + 5 + 1)).result = some R := by rw [← (result_eq D.follows hu).1]; exact hres
        rw [e]
        dsimp only
        rw [show (4 * s + 5 + 1) / 4 - 1 = s by omega]
        refine (ite_eq_left hv.2).trans ?_
        exact congrArg (renewed _ · R) eE
      rw [e6]
      unfold renewed
      by_cases hc : R ≤ E ∧ InTree (r.state v (4 * s + 6)).known.chains (r.state v (4 * s + 6)).known.root E
      · rw [ite_eq_left hc]
        refine (ite_eq_left (Or.inr ?_)).symm
        change R ≤ E ∧ InTree (r.at v (4 * s + 6)).known.chains (r.at v (4 * s + 6)).known.root E
        rw [hat]; exact hc
      · rw [ite_eq_right hc]
        refine (ite_eq_right ?_).symm
        rintro (h | h)
        · exact hn h
        · refine hc ?_
          change R ≤ E ∧ InTree (r.at v (4 * s + 6)).known.chains (r.at v (4 * s + 6)).known.root E at h
          rwa [hat] at h
    · have hn := not_not.1 (mt (veto hres).2 hv)
      rw [ite_eq_left (Or.inl hn)]
      refine ((D.record_succ v (4 * s + 5)).resolve_right ?_).trans eE
      rintro ⟨s', R', hs', -, h1, h2, -⟩
      obtain rfl : s' = s := by omega
      obtain rfl := Option.some.inj (hres.symm.trans h1)
      exact hv h2

/-- **What a node confirms at a count is part of its root or of its record then.** -/
theorem count_rec {v m C} (hC : r.outcome.confirms v m C) : C ≤ (r.state v (4 * m + 6)).known.root ∨ C ≤ record r v (4 * m + 6) := by
  have h1 := Optimistic.count_rec D.rounds.given D.rounds.notes ((confirms_iff D.follows D.two.1 D.two.2 D.valid.rules.tree).1 hC)
  rcases h1 with h1 | h1
  · left
    change C ≤ (r.at v (4 * m + 6)).known.root at h1
    rwa [at_id (by omega)] at h1
  · right
    rw [show 4 * m + 6 = 4 * (m + 1) + 2 by omega, D.rec_paper]; exact h1

end Sure

end Consensus.Layers.Optimistic.Link
end
