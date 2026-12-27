module
public import ConsensusLeanTest.Layers.Check.QuickRecovery
public import ConsensusLeanTest.Layers.Optimistic.Output
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas

public section

/-! # A proof of the claims about the output with optimistic confirmation

Not part of the design and not measured.

First come the records of a node, then its head, and then the claims for any run in which each
settled slot is a `Round`. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

/-! ## One step of a record -/

section
variable {has : Set B} {ρ E R C : B}
open Classical in
/-- What a newly confirmed block `R` makes of the record `E`. -/
@[expose] noncomputable def renew (has : Set B) (ρ E R : B) : B := if R ≤ E ∧ InTree has ρ E then E else R

theorem renew_cases : renew has ρ E R = E ∧ R ≤ E ∧ InTree has ρ E ∨ renew has ρ E R = R ∧ ¬ (R ≤ E ∧ InTree has ρ E) := by
  unfold renew
  split
  · exact Or.inl ⟨rfl, ‹_›⟩
  · exact Or.inr ⟨rfl, ‹_›⟩
/-- A part of the record stays, if neither the root nor the new block is against it. -/
theorem renew_keeps (hE : E ∈ has) (hC : C ≤ E) (hρ : ρ ≤ C) (hR : OneChain C R) : C ≤ renew has ρ E R := by
  rcases renew_cases (has := has) (ρ := ρ) (E := E) (R := R) with ⟨e, -⟩ | ⟨e, h⟩ <;> rw [e]
  · exact hC
  · exact hR.resolve_right fun h1 => h ⟨h1.trans hC, hE, hρ.trans hC⟩
theorem renew_gets : R ≤ renew has ρ E R := by
  rcases renew_cases (has := has) (ρ := ρ) (E := E) (R := R) with ⟨e, h, -⟩ | ⟨e, -⟩ <;> rw [e]
  exact h
theorem renew_mem (hE : E ∈ has) (hR : R ∈ has) : renew has ρ E R ∈ has := by
  rcases renew_cases (has := has) (ρ := ρ) (E := E) (R := R) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
end

/-- What the writes `ws` make of the record. -/
@[expose] noncomputable def renews (has : Set B) (ws : List (Write V B)) (E : B) : B := ws.foldl (fun E w => renew has w.limits.root E w.block) E

theorem renews_mem {has : Set B} : ∀ {ws : List (Write V B)} {E : B}, E ∈ has → (∀ w ∈ ws, w.block ∈ has) → renews has ws E ∈ has
  | [], _, h, _ => h
  | w :: ws, E, h, hw => renews_mem (ws := ws) (E := renew has w.limits.root E w.block) (renew_mem h (hw w List.mem_cons_self)) fun w' h' => hw w' (List.mem_cons_of_mem _ h')
theorem renews_keeps {has : Set B} {C : B} : ∀ {ws : List (Write V B)} {E : B}, E ∈ has → (∀ w ∈ ws, w.block ∈ has) → C ≤ E → (∀ w ∈ ws, w.limits.root ≤ C ∧ OneChain C w.block) → C ≤ renews has ws E
  | [], _, _, _, h, _ => h
  | w :: ws, E, hE, hw, h, h1 => renews_keeps (ws := ws) (E := renew has w.limits.root E w.block) (renew_mem hE (hw w List.mem_cons_self)) (fun w' h' => hw w' (List.mem_cons_of_mem _ h'))
      (renew_keeps hE h (h1 w List.mem_cons_self).1 (h1 w List.mem_cons_self).2) fun w' h' => h1 w' (List.mem_cons_of_mem _ h')
theorem renews_gets {has : Set B} {C : B} {w₀ : Write V B} (hC : C ≤ w₀.block) : ∀ {ws : List (Write V B)} {E : B}, E ∈ has → (∀ w ∈ ws, w.block ∈ has) → w₀ ∈ ws → (∀ w ∈ ws, w.limits.root ≤ C ∧ OneChain C w.block) → C ≤ renews has ws E
  | w :: ws, E, hE, hw, h, h1 => by
    have hm := renew_mem (ρ := w.limits.root) hE (hw w List.mem_cons_self)
    have hw' := fun w' h' => hw w' (List.mem_cons_of_mem _ h')
    have h1' := fun w' h' => h1 w' (List.mem_cons_of_mem _ h')
    rcases List.mem_cons.1 h with rfl | h
    · exact renews_keeps (ws := ws) (E := renew has w₀.limits.root E w₀.block) hm hw' (hC.trans renew_gets) h1'
    · exact renews_gets hC (ws := ws) (E := renew has w.limits.root E w.block) hm hw' h h1'
/-- The record is what was there, or one of the blocks. -/
theorem renews_from {has : Set B} : ∀ {ws : List (Write V B)} {E : B}, renews has ws E = E ∨ ∃ w ∈ ws, renews has ws E = w.block
  | [], _ => Or.inl rfl
  | w :: ws, E => by
    rcases renews_from (ws := ws) (E := renew has w.limits.root E w.block) with h | ⟨w', hw, h⟩
    · rcases renew_cases (has := has) (ρ := w.limits.root) (E := E) (R := w.block) with ⟨e, -⟩ | ⟨e, -⟩
      · exact Or.inl (h.trans e)
      · exact Or.inr ⟨w, List.mem_cons_self, h.trans e⟩
    · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw, h⟩

/-- **Locks are part of the record**, write by write. -/
theorem writes_below {size : Nat → Set V → Nat} {e : Fresh B} {s : Nat} {has : Set B} (ht : Tree B) : ∀ {ws : List (Write V B)} {S : Stock B} {E : B}, E ∈ has → (∀ w ∈ ws, w.block ∈ has) →
    S.AllowsAll size committee e s ws → (∀ L ∈ S.all, L.block ≤ E) → ∀ L ∈ (ws.foldl (Stock.write e s) S).all, L.block ≤ renews has ws E
  | [], _, _, _, _, _, h => h
  | w :: ws, S, E, hE, hw, ⟨h1, h2⟩, h => by
    refine writes_below ht (S := S.write e s w) (renew_mem hE (hw w List.mem_cons_self)) (fun w' h' => hw w' (List.mem_cons_of_mem _ h')) h2 ?_
    have old : ∀ L ∈ (S.stored w.limits).all, L.block ≤ renew has w.limits.root E w.block := fun L hL => by
      obtain ⟨M, hM, h3⟩ := stored_below L hL
      have hLE := h3.trans (h M hM)
      rcases renew_cases (has := has) (ρ := w.limits.root) (E := E) (R := w.block) with ⟨e, -⟩ | ⟨e, hn⟩ <;> rw [e]
      · exact hLE
      · have hf : w.limits.Fits L.block := by obtain (hL | hL) | hL := hL <;> exact store_fits hL
        rcases hf with hf | hf
        · exact (h1.2.2 L hL).resolve_left fun h4 => hn ⟨h4.trans hLE, hE, hf.1.trans hLE⟩
        · exact hf.trans h1.1
    rintro L ((hL | hL) | hL | hL)
    · exact old L (Or.inl (Or.inl hL))
    · exact old L (Or.inl (Or.inr hL))
    · exact old L (Or.inr hL)
    · obtain ⟨_, rfl, h4, -⟩ := put_from hL
      exact (h4 : L.block ≤ w.block).trans renew_gets

/-! ## The records of a run -/

/-- What the records need of a run. -/
structure Notes (Φ : V → Nat → Limits B) (q : Quick V B) (r : Run V B) : Prop where
  genesis : ∀ v t, ⊥ ∈ r.has v t
  blocks : ∀ v s d, d = 1 ∨ d = 2 → ∀ w ∈ q v s d, w.block ∈ r.has v (4 * s + d)
  roots : ∀ v s d, d = 1 ∨ d = 2 → ∀ w ∈ q v s d, w.limits.root ≤ (Φ v (4 * s + d)).root

/-- What a node confirms at the count of slot `s`, or early in it. -/
@[expose] def Origin (P : Parts V B) (q : Quick V B) (r : Run V B) (v : V) (s : Nat) (E : B) : Prop :=
  (∃ j < s, r.Confirms P v j E) ∨ ∃ j ≤ s, ∃ w ∈ q.all v j, E = w.block

section
variable {lo : Nat} (G : Given k c committee rank Φ dom q r lo) (N : Notes Φ q r)
include G N

theorem notes_blocks {v s} : ∀ w ∈ q.all v s, w.block ∈ r.has v (4 * s + 2) := fun w hw =>
  (List.mem_append.1 hw).elim (fun h => G.chain.stores v _ _ (by omega) (N.blocks v s 1 (Or.inl rfl) w h)) (N.blocks v s 2 (Or.inr rfl) w)
theorem notes_roots {v s} : ∀ w ∈ q.all v s, w.limits.root ≤ (Φ v (4 * s + 2)).root := fun w hw =>
  (List.mem_append.1 hw).elim (fun h => (N.roots v s 1 (Or.inl rfl) w h).trans (G.chain.climbs v _ _ (by omega))) (N.roots v s 2 (Or.inr rfl) w)

/-- A result is a block that the node has, above its root. -/
theorem result_in {v s R} (hR : r.result v s = some R) : R ∈ r.has v (4 * s + 2) ∧ (Φ v (4 * s + 6)).root ≤ R := by
  obtain ⟨qr, -⟩ := uncontestedReads G.counts G.domain G.knows G.finite G.chain G.law
  exact ⟨found_has G.counts G.chain G.knows hR le_rfl, qr.aboveRoot v s R hR⟩

/-- The record after a count. -/
theorem rec_cases (v : V) (s : Nat) : r.result v s = Option.none ∧ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (s + 1) = q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) ∨
    ∃ R, r.result v s = some R ∧ ((∃ X ∈ ((wide k c committee rank Φ dom q)).vetoes r v s, ¬ OneChain R X) ∧ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (s + 1) = q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) ∨
      (∀ X ∈ ((wide k c committee rank Φ dom q)).vetoes r v s, OneChain R X) ∧ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (s + 1) = renew (r.has v (4 * s + 6)) (Φ v (4 * s + 6)).root (q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s)) R) := by
  classical
  have e : (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (s + 1) = match r.result v s with
    | Option.none => q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s)
    | some R => if (∃ X ∈ ((wide k c committee rank Φ dom q)).vetoes r v s, ¬ OneChain R X) ∨ R ≤ q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) ∧ InTree (r.has v (4 * s + 6)) (Φ v (4 * s + 6)).root (q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s)) then q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) else R := rfl
  rw [e]
  rcases hR : r.result v s with _ | R
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨R, rfl, ?_⟩
    by_cases hv : ∃ X ∈ ((wide k c committee rank Φ dom q)).vetoes r v s, ¬ OneChain R X
    · exact Or.inl ⟨hv, ite_eq_left (Or.inl hv)⟩
    · refine Or.inr ⟨by push Not at hv; exact hv, ?_⟩
      unfold renew
      by_cases h : R ≤ q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) ∧ InTree (r.has v (4 * s + 6)) (Φ v (4 * s + 6)).root (q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s))
      · exact (ite_eq_left (Or.inr h)).trans (ite_eq_left h).symm
      · exact (ite_eq_right (fun h' => h'.elim hv h)).trans (ite_eq_right h).symm

theorem early_mem {v s} (h : (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s ∈ r.has v (4 * s + 2)) : q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) ∈ r.has v (4 * (s + 1) + 2) :=
  renews_mem (ws := q.all v (s + 1)) (G.chain.stores v _ _ (by omega) h) (notes_blocks G N)
theorem rec_mem (v : V) : ∀ s, (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s ∈ r.has v (4 * s + 2) := by
  intro s
  induction s with
  | zero => exact N.genesis v _
  | succ s ih =>
    have h1 := early_mem G N ih
    rcases rec_cases G N v s with ⟨-, e⟩ | ⟨R, hR, ⟨-, e⟩ | ⟨-, e⟩⟩ <;> rw [e]
    · exact h1
    · exact h1
    · exact renew_mem h1 (G.chain.stores v _ _ (by omega) (result_in G N hR).1)

/-- Where a record comes from. -/
theorem rec_from (v : V) : ∀ s, (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s = ⊥ ∨ Origin (wide k c committee rank Φ dom q) q r v s ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) := by
  intro s
  induction s with
  | zero => exact Or.inl rfl
  | succ s ih =>
    have h1 : q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) = ⊥ ∨ Origin (wide k c committee rank Φ dom q) q r v (s + 1) (q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s)) := by
      rcases renews_from (has := r.has v (4 * (s + 1) + 2)) (ws := q.all v (s + 1)) (E := (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) with e | ⟨w, hw, e⟩
      · rw [show q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) = (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s from e]
        exact ih.imp id fun h => h.imp (fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩) fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩
      · exact Or.inr (Or.inr ⟨s + 1, le_rfl, w, hw, e⟩)
    rcases rec_cases G N v s with ⟨-, e⟩ | ⟨R, hR, ⟨-, e⟩ | ⟨hv, e⟩⟩ <;> rw [e]
    · exact h1
    · exact h1
    · rcases renew_cases (has := r.has v (4 * s + 6)) (ρ := (Φ v (4 * s + 6)).root) (E := q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s)) (R := R) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact h1
      · exact Or.inr (Or.inl ⟨s, Nat.lt_succ_self s, ⟨R, Or.inl hR, le_rfl⟩, hv⟩)

/-- **Every lock is part of the record**, before the count and after it. -/
theorem rec_step {v s} (ih : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v s).all, L.block ≤ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) : ∀ L ∈ (atCount k c committee Φ q r v s).all, L.block ≤ q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) := by
  classical
  have ht := G.chain.tree
  have hE : (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s ∈ r.has v (4 * (s + 1) + 2) := G.chain.stores v _ _ (by omega) (rec_mem G N v s)
  have w1 := fun w (hw : w ∈ q v (s + 1) 1) => notes_blocks G N w (List.mem_append_left _ hw)
  have w2 := fun w (hw : w ∈ q v (s + 1) 2) => notes_blocks G N w (List.mem_append_right _ hw)
  have e : q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s) = renews (r.has v (4 * (s + 1) + 2)) (q v (s + 1) 2) (renews (r.has v (4 * (s + 1) + 2)) (q v (s + 1) 1) ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s)) := List.foldl_append
  rw [e]
  refine writes_below ht (renews_mem hE w1) w2 (G.rule.may v s).2 ?_
  have h1 := writes_below ht hE w1 (G.rule.may v s).1 ih
  change ∀ L ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).all, _
  split
  · exact fun L hL => let ⟨M, hM, h2⟩ := voted_below L hL; h2.trans (h1 M hM)
  · exact h1
theorem rec_below (v : V) : ∀ s, ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v s).all, L.block ≤ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s := by
  classical
  intro s
  induction s with
  | zero => rintro L ((h | h) | h) <;> exact h.elim
  | succ s ih =>
    have h1 := rec_step G N ih
    have ht := G.chain.tree
    set E := q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s)
    -- a lock is one that was kept, or a new one that comes with a result
    have cases' : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v (s + 1)).all, L ∈ (kept k c committee Φ q r v s).all ∨ ∃ R, r.result v s = some R ∧ ∃ N ≤ R, L.block ≤ N ∧ ∀ M ∈ (kept k c committee Φ q r v s).all, OneChain N M.block := by
      obtain ⟨s1, s2⟩ := stock_succ (k := k) (c := c) (committee := committee) (Φ := Φ) (q := q) (r := r) (v := v) (s := s)
      rintro L ((hL | hL) | hL)
      · obtain ⟨hl, hL | ⟨M, hM, h3, h4⟩⟩ := s1 L hL
        · exact Or.inl (Or.inl hL)
        · obtain ⟨R, hR, h5⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ M hM (by omega)
          exact Or.inr ⟨R, hR, _, (highestUpTo_le _ _).trans h5, h3, highestUpTo_stays (stays := fun X => ∀ M ∈ (kept k c committee Φ q r v s).all, OneChain X M.block) (fun _ _ => Or.inl bot_le) M.block⟩
      · exact Or.inl (Or.inr (s2 L hL).2)
      · exact hL.elim
    have kE : ∀ L ∈ (kept k c committee Φ q r v s).all, L.block ≤ E := by
      unfold kept
      split
      · exact h1
      · exact fun L hL => let ⟨M, hM, h2⟩ := stored_below L hL; h2.trans (h1 M hM)
    intro L hL
    rcases rec_cases G N v s with ⟨h0, e⟩ | ⟨R, hR, h⟩
    · rw [e]
      exact (cases' L hL).elim (kE L) fun ⟨R, hR, _⟩ => absurd (h0.symm.trans hR) (Option.some_ne_none R).symm
    have eK : kept k c committee Φ q r v s = (atCount k c committee Φ q r v s).stored (Φ v (4 * s + 6)) := by unfold kept; rw [ite_eq_right (by rw [hR]; exact Option.some_ne_none R)]
    have hroot := (result_in G N hR).2
    rcases h with ⟨⟨_, ⟨X, hX, rfl⟩, hn⟩, e⟩ | ⟨hv, e⟩ <;> rw [e]
    · rcases cases' L hL with hL | ⟨R', hR', M, h2, h3, h4⟩
      · exact kE L hL
      · obtain rfl := Option.some.inj (hR.symm.trans hR')
        have hX : X ∈ (kept k c committee Φ q r v s).all := eK ▸ hX
        exact h3.trans (((h4 X hX).resolve_right fun h5 => hn (Or.inr (h5.trans h2))).trans (kE X hX))
    · rcases cases' L hL with hL | ⟨R', hR', M, h2, h3, -⟩
      · have one : OneChain R L.block := hv _ ⟨L, eK ▸ hL, rfl⟩
        have hf : (Φ v (4 * s + 6)).Fits L.block := by rw [eK] at hL; obtain (hL | hL) | hL := hL <;> exact store_fits hL
        rcases renew_cases (has := r.has v (4 * s + 6)) (ρ := (Φ v (4 * s + 6)).root) (E := E) (R := R) with ⟨e, -⟩ | ⟨e, h⟩ <;> rw [e]
        · exact kE L hL
        · rcases hf with hf | hf
          · exact one.resolve_left fun h5 => h ⟨h5.trans (kE L hL), early_mem G N (rec_mem G N v s), hf.1.trans (kE L hL)⟩
          · exact hf.trans hroot
      · obtain rfl := Option.some.inj (hR.symm.trans hR')
        exact (h3.trans h2).trans renew_gets

/-- What a node confirms at a count is part of its root or of its record then. -/
theorem count_rec {v m C} (hC : r.Confirms (wide k c committee rank Φ dom q) v m C) : C ≤ (Φ v (4 * m + 6)).root ∨ C ≤ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (m + 1) := by
  obtain ⟨⟨R, hR, hCR⟩, hX⟩ := hC
  rcases hR with hR | ⟨-, -, hR⟩
  swap
  · exact Or.inl (Option.some.inj hR ▸ hCR)
  right
  rcases rec_cases G N v m with ⟨h0, -⟩ | ⟨R', hR', h⟩
  · exact absurd (h0.symm.trans hR) (Option.some_ne_none R).symm
  obtain rfl := Option.some.inj (hR.symm.trans hR')
  rcases h with ⟨⟨_, ⟨X, hXm, rfl⟩, hn⟩, e⟩ | ⟨-, e⟩ <;> rw [e]
  · obtain ⟨M, hM, h2⟩ := stored_below X hXm
    exact ((hX _ ⟨X, hXm, rfl⟩).resolve_right fun h => hn (Or.inr (h.trans hCR))).trans (h2.trans (rec_step G N (rec_below G N v m) M hM))
  · exact hCR.trans renew_gets

/-- A part of the record stays through a slot, if nothing is against it. -/
theorem rec_next {v s C} (hC : C ≤ q.renews r v (s + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s)) (hr : (Φ v (4 * s + 6)).root ≤ C) (hR : ∀ R, r.result v s = some R → OneChain C R) : C ≤ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (s + 1) := by
  rcases rec_cases G N v s with ⟨-, e⟩ | ⟨R, hR', ⟨-, e⟩ | ⟨-, e⟩⟩ <;> rw [e]
  · exact hC
  · exact hC
  · exact renew_keeps (early_mem G N (rec_mem G N v s)) hC hr (hR R hR')
theorem rec_stays {v C n} (hC : C ≤ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v n) : ∀ n' ≥ n, (n < n' → (Φ v (4 * n' + 2)).root ≤ C) → (∀ m, n ≤ m → m < n' → (∀ R, r.result v m = some R → OneChain C R) ∧ ∀ w ∈ q.all v (m + 1), OneChain C w.block) → C ≤ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v n' := by
  intro n' h
  induction n', h using Nat.le_induction with
  | base => exact fun _ _ => hC
  | succ m hm ih =>
    intro hr one
    have hr := hr (by omega)
    have h1 := ih (fun _ => (G.chain.climbs v _ _ (by omega)).trans hr) fun i h1 h2 => one i h1 (by omega)
    obtain ⟨o1, o2⟩ := one m hm (Nat.lt_succ_self m)
    exact rec_next G N (renews_keeps (ws := q.all v (m + 1)) (G.chain.stores v _ _ (by omega) (rec_mem G N v m)) (notes_blocks G N) h1 fun w hw => ⟨(notes_roots G N w hw).trans hr, o2 w hw⟩) hr o1
end

/-! ## Heads -/

omit [Finite V] in
theorem root_le_head {live : Set B} {v t H} (hH : Today.HeadFrom rank r Φ live v t H) : (Φ v t).root ≤ H := by
  obtain ⟨H₀, ⟨X, hX, hw, -⟩, h⟩ := hH
  refine (?_ : _ ≤ H₀).trans (h.elim (fun e => e ▸ le_rfl) fun h => h.1.le)
  exact forHead_root.symm.le.trans ((hX.2 (Or.inl rfl)).trans (walk_le hw))

namespace Turn
variable {s lo : Nat} (T : Turn k c committee rank Φ dom q r s lo)
include T

/-- **A head extends a block that enough votes are for**, if finality does not rule it out and no live lock is against it. -/
theorem head_ge {live : Set B} {v t H C} (e : slotAt t = s) (hr : OneChain C (Φ v t).root) (hfit : (Φ v t).root ≤ C → (Φ v t).Fits C) (hl : ∀ X ∈ live, OneChain C X)
    (votes : (Φ v t).root ≤ C → Majority count s (r.look v s (t - 4 * s) t).resolved (r.look v s (t - 4 * s) t).all C ∨ Heavy count committee s (r.look v s (t - 4 * s) t) C) (hH : Today.HeadFrom rank r Φ live v t H) : C ≤ H := by
  have ht := T.chain.tree
  have hroot := root_le_head hH
  rcases hr with hr | hRC
  · exact hr.trans hroot
  have hm := votes hRC
  have hin := hfit hRC
  obtain ⟨H₀, ⟨X, hX, hw, he⟩, h'⟩ := hH
  rw [e] at hX hw he
  refine (?_ : C ≤ H₀).trans (h'.elim (fun e => e ▸ le_rfl) fun h => h.1.le)
  have hRX : (Φ v t).root ≤ X := forHead_root.symm.le.trans (hX.2 (Or.inl rfl))
  have one : OneChain C X := by
    rcases hX.1 with e | ⟨Y, hY, rfl⟩
    · rw [e, forHead_root]; exact Or.inr hRC
    · exact one_down ht (hl Y hY) le_rfl (highestUpTo_le _ _)
  refine one.elim (·.trans (walk_le hw)) fun hle => ?_
  rcases hin with hin | hin
  · have cr : ∀ D, X < D → D ≤ C → D ∈ (forHead Φ (fun _ _ => Set.univ) v s t).cross := fun D h1 h2 => by
      rw [Today.forHead_univ]
      exact cross_between hin (hRX.trans h1.le) h2
    have hl := T.looked (show Backed (r.look v s (t - 4 * s) t).all (r.seen v s (t - 4 * s)) from backed_of le_rfl) T.from'
    rcases hm with hm | hm
    · exact walk_le (walkPasses V B count rank _ _ s _ X C H₀ look_sub T.counts ht ((T.finite v _).subset forHead_sub) hle hm cr hw he).2
    · exact walk_le (heavy_passes look_sub T.counts ht ((T.finite v _).subset forHead_sub) hle hl.1 hl.2 hm cr hw he).2
  · exact (hin.trans hRX).trans (walk_le hw)

/-- What all voted for has a majority at any later moment of the slot. -/
theorem look_all {v t d C} (hC : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor s C) (hv : v ∈ r.up s d) (h2 : 2 ≤ d) (h6 : d ≤ 6) (ht : 4 * s + 2 ≤ t) (hr : (Φ v t).root ≤ C) : Majority count s (r.look v s d t).resolved (r.look v s d t).all C :=
  T.counted.all s C T.good.toOnTime hC v (T.chain.before s 2 d h2 hv) t ht (fun y hy => hr.trans (hC y hy)) v d _ _ (resolved_mono T.chain hv h2 h6 le_rfl) (backed_of le_rfl)

/-- And what a node confirmed early is backed by its own votes. -/
theorem look_own {v t d C} (hC : ∃ w ∈ q.all v s, C ≤ w.block) (hv : v ∈ r.up s d) (h2 : 2 ≤ d) (h6 : d ≤ 6) (ht : 4 * s + 2 ≤ t) (hr : (Φ v t).root ≤ C) : Heavy count committee s (r.look v s d t) C := by
  obtain ⟨w, hw, hCw⟩ := hC
  obtain ⟨n, rfl⟩ := T.start ⟨v, w, hw, hCw⟩
  have h3 := (quick_allowed T.rule w hw).2
  have g := T.rule.genuine v _ w hw
  have own : w.votes.all ⊆ r.seen v (n + 1) d := by
    rcases List.mem_append.1 hw with h | h
    · exact (T.rule.own v (n + 1) 1 (T.chain.before _ 1 d (by omega) hv) w h).trans (T.chain.keeps _ d h6 v hv 1 (by omega))
    · exact (T.rule.own v (n + 1) 2 (T.chain.before _ 2 d h2 hv) w h).trans (T.chain.keeps _ d h6 v hv 2 h2)
  have h4 : backers w.votes w.block ∩ committee (n + 1) ⊆ (votedTwice (r.look v (n + 1) d t).all ∪ support (r.look v (n + 1) d t).resolved (r.look v (n + 1) d t).all C) ∩ committee (n + 1) := by
    rintro y ⟨⟨X, hX, hLX⟩, hy⟩
    refine ⟨?_, hy⟩
    by_cases h5 : y ∈ votedTwice (r.look v (n + 1) d t).all
    · exact Or.inl h5
    · exact Or.inr ⟨⟨X, ⟨own (g.1 hX), T.chain.stores v _ _ (by omega) (T.blocks v n w hw _ hX), (T.chain.roots v _).le.trans (hr.trans (hCw.trans hLX))⟩, hCw.trans hLX⟩, once_iff.1 h5⟩
  have h5 := Set.ncard_le_ncard h4 (Set.toFinite _)
  unfold ThreeQuarters at h3
  exact h3.trans (Nat.mul_le_mul_left 4 h5)
end Turn

namespace Round
variable {s lo : Nat} (T : Round k c committee rank Φ dom q r s lo)
include T

/-- Finality rules out nothing that is carried, until the vote of the next slot. -/
theorem fits {v t C} (hv : v ∈ r.up s 2) (h1 : 4 * s + 2 ≤ t) (h2 : t ≤ 4 * (s + 1) + 1) (hC : Carried (wide k c committee rank Φ dom q) q r s C) (hr : (Φ v t).root ≤ C) : (Φ v t).Fits C := by
  have h0 : (Φ v (4 * s + 2)).root ≤ (Φ v t).root := T.chain.climbs v _ _ h1
  obtain ⟨M, ⟨hM, hrM⟩, top⟩ := greatest (S := {X | Carried (wide k c committee rank Φ dom q) q r s X ∧ (Φ v (4 * s + 2)).root ≤ X}) ((T.knows.finite v (4 * s + 2)).subset fun X hX => T.there hX.1 hv hX.2)
    ⟨_, T.root v _ (by omega), le_rfl⟩ fun X hX Y hY => T.carried_one hX.1 hY.1
  have hMs : M ∈ (Φ v t).stop := T.free v t h2 M (T.chain.stores v _ _ h1 (T.there hM hv hrM)) fun X hX =>
    (T.carried_one hX (T.root v (4 * s + 2) (by omega))).elim (·.trans hrM) fun h => top ⟨hX, h⟩
  exact Or.inl ⟨hr, M, hMs, top ⟨hC, h0.trans hr⟩⟩

/-- **The head of a reader** extends what all voted for, and what the reader confirmed early. -/
theorem head {live : Set B} {v t H C} (e : slotAt t = s) (hv : v ∈ r.up s (t - 4 * s)) (hl : ∀ X ∈ live, Carried (wide k c committee rank Φ dom q) q r s X ∨ ∃ E ∈ q.all v (s + 1), X ≤ E.block) (hC : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor s C ∨ ∃ w ∈ q.all v s, C ≤ w.block) (hH : Today.HeadFrom rank r Φ live v t H) : C ≤ H := by
  have cC : Carried (wide k c committee rank Φ dom q) q r s C := hC.imp id fun ⟨w, hw, h⟩ => ⟨v, w, hw, h⟩
  by_cases ht : 2 ≤ t
  swap
  · -- before any vote
    have h0 : s = 0 := by unfold slotAt at e; omega
    subst h0
    rcases hC with hC | ⟨w, hw, h⟩
    · obtain ⟨x, hx⟩ := T.counted.someone _ T.good.toOnTime
      exact ((hC x hx).trans (T.chain.start x hx).le).trans bot_le
    · obtain ⟨n, h⟩ := T.start ⟨v, w, hw, h⟩
      omega
  obtain ⟨t1, t2⟩ := Today.slotAt_le ht
  rw [e] at t1 t2
  have hv2 := T.chain.before s 2 (t - 4 * s) (by omega) hv
  refine T.toTurn.head_ge e (T.carried_one cC (T.root v t (by omega))) (T.fits hv2 t1 (by omega) cC) (fun X hX => ?_) (fun hr => ?_) hH
  · rcases hl X hX with h | ⟨E, hE, h⟩
    · exact T.carried_one cC h
    · obtain ⟨x, hx, h1⟩ := (T.sound (s + 1) (Nat.le_succ_of_le T.from')).voted v E hE
      exact T.chain.tree _ _ _ (T.next (Or.inl cC) x hx) (h.trans h1)
  · exact hC.imp (fun hC => T.look_all hC hv (by omega) (by omega) t1 hr) fun hC => T.look_own hC hv (by omega) (by omega) t1 hr
end Round

/-! ## Live locks -/

/-- A lock that is live after the count at which a rule wrote it comes with a result. -/
theorem written_result {v j H} {M : Lock B} (hM : M ∈ (Today.locks count committee k c).writes j (fun i _ => r.notes v i) H) (hl : j + 1 ≤ M.last) : ∃ R, r.result v j = some R ∧ M.block ≤ R := by
  rcases hM with ⟨-, h5, h6⟩ | ⟨-, -, -, h7⟩
  · exact h5.2 j le_rfl (by omega)
  · exact h7.1.1.1

/-- Where a live lock comes from: from the vote that the node just cast, from what it held when the slot began, or from its last count. -/
theorem live_cases {v t X} (hX : X ∈ liveAt k c committee Φ q r (goldilocks k c committee rank Φ dom q) v t) : (t = 4 * slotAt t + 5 ∧ X ∈ r.locks (wide k c committee rank Φ dom q) v (slotAt t + 1)) ∨ (t = 4 * slotAt t + 4 ∧ ∃ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v (slotAt t)).all, X = L.block) ∨
    ∃ m, slotAt t = m + 1 ∧ ((∃ L ∈ ((Quick.after (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v m ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v m)).older, X ≤ L.block) ∨ (∃ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v m).recent, X ≤ L.block) ∨ (∃ w ∈ q.all v (m + 1), X ≤ w.block) ∨ ∃ R, r.result v m = some R ∧ X ≤ R) := by
  classical
  rcases hs : slotAt t with _ | s
  · unfold liveAt at hX
    dsimp only [Set.mem_ofPred_eq] at hX
    rw [hs] at hX
    exact Or.inl ⟨by omega, hX.2⟩
  · unfold liveAt at hX
    dsimp only [Set.mem_ofPred_eq] at hX
    rw [hs] at hX
    dsimp only at hX
    split at hX
    · exact Or.inl ⟨by omega, hX⟩
    split at hX
    · obtain ⟨L, ⟨hL, hl⟩, rfl⟩ := hX
      obtain ⟨k1, k2, k3⟩ := kept_from (k := k) (c := c) (committee := committee) (Φ := Φ) (q := q) (r := r) (v := v) (s := s)
      refine Or.inr (Or.inr ⟨s, rfl, ?_⟩)
      obtain (((hL | hL) | hL) | hL) | hL := hL
      · obtain ⟨M, hM, h1, -⟩ := k1 L hL
        obtain ⟨M', hM', h2, -⟩ := writes_older M hM
        exact Or.inl ⟨M', hM', h1.trans h2⟩
      · obtain ⟨M, hM, h1, -⟩ := k2 L hL
        obtain ⟨M', hM', h2, -⟩ := count_recent M hM
        exact Or.inr (Or.inl ⟨M', hM', h1.trans h2⟩)
      · obtain ⟨_, ⟨⟨M, hM, rfl⟩, -⟩, h1, h2⟩ := store_from hL
        obtain ⟨R, hR, h3⟩ := written_result hM (hl.trans h2.le)
        exact Or.inr (Or.inr (Or.inr ⟨R, hR, (h1.trans (highestUpTo_le _ _)).trans h3⟩))
      · obtain ⟨M, hM, h1, -⟩ := k3 L hL
        obtain ⟨w, hw, h2, -⟩ := count_new M hM
        exact Or.inr (Or.inr (Or.inl ⟨w, hw, h1.trans h2⟩))
      · exact hL.elim
    · obtain ⟨L, hL, rfl⟩ := hX
      exact Or.inr (Or.inl ⟨by unfold slotAt at hs; omega, L, hL, rfl⟩)

/-- So it is one of this slot or an earlier one, or from a write before the vote, or comes with a result of the last slot. -/
theorem live_from {v t X} (hX : X ∈ liveAt k c committee Φ q r (goldilocks k c committee rank Φ dom q) v t) : (∃ i ≤ slotAt t, ∃ Y ∈ ((wide k c committee rank Φ dom q)).holds r v i, X ≤ Y) ∨ (t = 4 * slotAt t + 5 ∧ ∃ E ∈ q v (slotAt t + 1) 1, X ≤ E.block) ∨
    ∃ m, slotAt t = m + 1 ∧ ∃ R, r.result v m = some R ∧ X ≤ R := by
  rcases live_cases hX with ⟨e, hX⟩ | ⟨-, L, hL, rfl⟩ | ⟨m, e, ⟨L, hL, h⟩ | ⟨L, hL, h⟩ | ⟨w, hw, h⟩ | h⟩
  · rcases binds_from hX with ⟨Y, hY, h⟩ | ⟨-, E, hE, h⟩
    · exact Or.inl ⟨_, le_rfl, Y, hY, h⟩
    · exact Or.inr (Or.inl ⟨e, E, hE, h⟩)
  · exact Or.inl ⟨_, le_rfl, _, Or.inl ⟨L, hL, rfl⟩, le_rfl⟩
  · obtain ⟨M, hM, h2, -⟩ := after_older L hL
    exact Or.inl ⟨m, by omega, _, stock_holds (Or.inl hM), h.trans h2⟩
  · exact Or.inl ⟨m, by omega, _, stock_holds (Or.inr hL), h⟩
  · exact Or.inl ⟨m + 1, by omega, _, Or.inr ⟨w, hw, rfl⟩, h⟩
  · exact Or.inr (Or.inr ⟨m, e, h⟩)

/-! ## The claims, if each settled slot is a round -/

/-- What is known of a block in slot `n`: it is solid, or somebody confirmed it early in the next slot. -/
@[expose] def Kn (P : Parts V B) (q : Quick V B) (r : Run V B) (n : Nat) (C : B) : Prop := (Carried P q r n C ∨ r.Found n C) ∨ Quickly q (n + 1) C

/-- The record at a time. -/
theorem disp_record {head : V → Nat → B} (v : V) (t : Nat) : ((q.display r (goldilocks k c committee rank Φ dom q) head)).record v t = if t = 4 * slotAt t + 5 then q.renews r v (slotAt t + 1) 1 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (slotAt t)) else (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (slotAt t) := rfl

/-- A part of the record after a count is part of what counts until the next count, if nothing is against it. -/
theorem kept_of {lo : Nat} (G : Given k c committee rank Φ dom q r lo) (N : Notes Φ q r) {head : V → Nat → B} {v t C} (one : OneChain C (Φ v t).root) (h2 : C ≤ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (slotAt t))
    (hw : t = 4 * slotAt t + 5 → ∀ w ∈ q v (slotAt t + 1) 1, OneChain C w.block) : C ≤ (q.display r (goldilocks k c committee rank Φ dom q) head).kept v t := by
  have t1 : slotAt t = 0 ∧ t < 2 ∨ 4 * slotAt t + 2 ≤ t ∧ t ≤ 4 * slotAt t + 5 := by unfold slotAt; omega
  have hroot : (Φ v t).root ≤ (q.display r (goldilocks k c committee rank Φ dom q) head).kept v t := root_le_orRoot _ _ _
  rcases one with h1 | h1
  · exact h1.trans hroot
  have mem : (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (slotAt t) ∈ r.has v t := by
    rcases t1 with ⟨e, -⟩ | h
    · rw [e]; exact N.genesis v t
    · exact G.chain.stores v _ _ h.1 (rec_mem G N v _)
  have ok : ∀ {E}, C ≤ E → E ∈ r.has v t → C ≤ orRoot (r.has v t) (Φ v t).root E := fun h3 h4 => by
    unfold orRoot
    rw [ite_eq_left (show InTree (r.has v t) (Φ v t).root _ from ⟨h4, h1.trans h3⟩)]
    exact h3
  change C ≤ orRoot (r.has v t) (Φ v t).root ((q.display r (goldilocks k c committee rank Φ dom q) head).record v t)
  rw [disp_record]
  split
  · rename_i e
    have w1 : ∀ w ∈ q v (slotAt t + 1) 1, w.block ∈ r.has v t := fun w hw => by
      have := N.blocks v (slotAt t + 1) 1 (Or.inl rfl) w hw
      rwa [show 4 * (slotAt t + 1) + 1 = t by omega] at this
    have w2 : ∀ w ∈ q v (slotAt t + 1) 1, w.block ∈ r.has v (4 * (slotAt t + 1) + 2) := fun w hw => G.chain.stores v _ _ (by omega) (w1 w hw)
    refine ok ?_ ?_
    · refine renews_keeps (ws := q v (slotAt t + 1) 1) (G.chain.stores v _ _ (by omega) mem) w2 h2 fun w hw' => ⟨?_, hw e w hw'⟩
      have := N.roots v (slotAt t + 1) 1 (Or.inl rfl) w hw'
      rw [show 4 * (slotAt t + 1) + 1 = t by omega] at this
      exact this.trans h1
    · rcases renews_from (has := r.has v (4 * (slotAt t + 1) + 2)) (ws := q v (slotAt t + 1) 1) (E := (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (slotAt t)) with e | ⟨w, hw, e⟩
      · rw [show q.renews r v (slotAt t + 1) 1 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (slotAt t)) = (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (slotAt t) from e]; exact mem
      · rw [show q.renews r v (slotAt t + 1) 1 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (slotAt t)) = w.block from e]; exact w1 w hw
  · exact ok h2 mem

/-- What the claims need of a run: each settled slot is a round, and what a node holds there is carried, from slot `h` on. -/
structure Rounds (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (life g h : Nat) (lo : Nat := 0) : Prop where
  given : Given k c committee rank Φ dom q r lo
  notes : Notes Φ q r
  round : ∀ s, (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s → Round k c committee rank Φ dom q r s lo
  /-- The locks of a node that is up when it may propose. -/
  stock : ∀ v s, h ≤ s → (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s → v ∈ r.up s 4 → ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v s).all, Carried (wide k c committee rank Φ dom q) q r s L.block
  /-- What a node that counted slot `m` had before the count, and its result. -/
  counted : ∀ v m, h ≤ m + 1 → (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (m + 1) → v ∈ r.awake m → (∀ L ∈ ((Quick.after (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v m ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v m)).older, Carried (wide k c committee rank Φ dom q) q r (m + 1) L.block) ∧
    (∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v m).recent, Carried (wide k c committee rank Φ dom q) q r (m + 1) L.block) ∧ ∀ R, r.result v m = some R → Carried (wide k c committee rank Φ dom q) q r (m + 1) R
  near : h ≤ g + 1
  soon : g = 0 ∨ life ≤ 1

/-- The same with a head on paper. -/
structure Shown (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (head : V → Nat → B) (life g h : Nat) (lo : Nat := 0) : Prop extends
    Rounds k c committee rank Φ dom q r life g h lo where
  heads : ∀ v t, (q.display r (goldilocks k c committee rank Φ dom q) head).reads v t → Today.HeadFrom rank r Φ (liveAt k c committee Φ q r (goldilocks k c committee rank Φ dom q) v t) v t (head v t)
  /-- What a node confirms early in the first settled slot is in its record after the count of the slot before. -/
  first : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g g → ∀ v, ∀ w ∈ q.all v g, ∀ C ≤ w.block, (Φ v (4 * g + 2)).root ≤ C → C ≤ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v g

namespace Rounds
variable {life g h lo : Nat} (D : Rounds k c committee rank Φ dom q r life g h lo)
include D

theorem between {n m i : Nat} (hn : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g n) (hm : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m) (h1 : n ≤ i) (h2 : i ≤ m) : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g i := by
  have a := hn.2
  exact ⟨fun j h3 h4 => hm.1 j h3 (by omega), by omega, by omega⟩
theorem solid_all {n m C} (hn : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g n) (hm : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m) (h : n < m) (hC : Carried (wide k c committee rank Φ dom q) q r n C ∨ r.Found n C) : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor m C := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  exact round_later hC i (by omega) fun j h1 h2 => D.round j (D.between hn hm h1 (by omega))
theorem kn_car {n m C} (hn : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g n) (hm : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m) (h : n < m) (hC : Kn (wide k c committee rank Φ dom q) q r n C) : Carried (wide k c committee rank Φ dom q) q r m C := by
  rcases hC with hC | hC
  · exact Or.inl (D.solid_all hn hm h hC)
  · rcases (show n + 1 ≤ m from h).lt_or_eq with h' | rfl
    · exact Or.inl (D.solid_all (D.between hn hm (by omega) (by omega)) hm h' (Or.inl (Or.inr hC)))
    · exact Or.inr hC
theorem kn_all {n m C} (hn : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g n) (hm : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m) (h : n + 1 < m) (hC : Kn (wide k c committee rank Φ dom q) q r n C) : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor m C :=
  D.solid_all (D.between hn hm (by omega) h.le) hm h (Or.inl (D.kn_car hn (D.between hn hm (by omega) h.le) (Nat.lt_succ_self n) hC))
theorem solid_one {n X Y} (hn : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g n) (hX : Carried (wide k c committee rank Φ dom q) q r n X ∨ r.Found n X) (hY : Carried (wide k c committee rank Φ dom q) q r n Y ∨ r.Found n Y) : OneChain X Y :=
  have T := D.round n hn
  T.toTurn.solid_one (fun w => T.solid hX _ (T.root w _ (by omega))) hX hY
/-- Two such blocks are on one chain. -/
theorem kn_one {n m C E} (hn : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g n) (hm : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m) (hC : Kn (wide k c committee rank Φ dom q) q r n C) (hE : Kn (wide k c committee rank Φ dom q) q r m E) : OneChain C E := by
  have ht := D.given.chain.tree
  have key : ∀ {n m C E}, (q.outcome (wide k c committee rank Φ dom q) r).Settled life g n → (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m → n ≤ m → Kn (wide k c committee rank Φ dom q) q r n C → Kn (wide k c committee rank Φ dom q) q r m E → OneChain C E := by
    intro n m C E hn hm hnm hC hE
    -- a block that is solid now, and one confirmed early in the next slot
    have mix : ∀ {X Y}, Carried (wide k c committee rank Φ dom q) q r m X ∨ r.Found m X → Quickly q (m + 1) Y → OneChain X Y := fun hX ⟨v, w, hw, h⟩ =>
      let ⟨x, hx, h1⟩ := (D.given.sound (m + 1) (Nat.le_succ_of_le (D.round m hm).from')).voted v w hw
      ht _ _ _ ((D.round m hm).next hX x hx) (h.trans h1)
    have early : ∀ {X Y}, Quickly q (m + 1) X → Quickly q (m + 1) Y → OneChain X Y := fun ⟨v, w, hw, h⟩ ⟨v', w', hw', h'⟩ => one_down ht ((D.given.sound (m + 1) (Nat.le_succ_of_le (D.round m hm).from')).one v v' w hw w' hw') h h'
    rcases hnm.lt_or_eq with h | rfl
    · have hC := D.kn_car hn hm h hC
      exact hE.elim (D.solid_one hm (Or.inl hC)) (mix (Or.inl hC))
    · exact hC.elim (fun hC => hE.elim (D.solid_one hm hC) (mix hC)) fun hC => hE.elim (fun hE => (mix hE hC).symm) (early hC)
  rcases le_total n m with h | h
  · exact key hn hm h hC hE
  · exact (key hm hn h hE hC).symm

/-- Nothing that a node confirms in a settled slot, or early in the next one, is against such a block. -/
theorem quiet {n m C v} (hn : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g n) (hm : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m) (hC : Kn (wide k c committee rank Φ dom q) q r n C) : (∀ R, r.result v m = some R → OneChain C R) ∧ ∀ w ∈ q.all v (m + 1), OneChain C w.block :=
  ⟨fun R hR => D.kn_one hn hm hC (Or.inl (Or.inr ⟨v, R, hR, le_rfl⟩)), fun w hw => D.kn_one hn hm hC (Or.inr ⟨v, w, hw, le_rfl⟩)⟩
theorem root_kn {v t n} (hn : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g n) (ht : t ≤ 4 * (n + 1) + 2) : Kn (wide k c committee rank Φ dom q) q r n (Φ v t).root := Or.inl (Or.inl ((D.round n hn).root v t ht))

/-- All live locks of a reader are carried, or from its writes in the slot that has begun. -/
theorem live {head : V → Nat → B} {v t} (h1 : h ≤ slotAt t) (hv : (q.display r (goldilocks k c committee rank Φ dom q) head).reads v t) : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t) → ∀ X ∈ liveAt k c committee Φ q r (goldilocks k c committee rank Φ dom q) v t, Carried (wide k c committee rank Φ dom q) q r (slotAt t) X ∨ ∃ E ∈ q.all v (slotAt t + 1), X ≤ E.block := by
  intro hs X hX
  rcases live_cases hX with ⟨e, hX⟩ | ⟨e, L, hL, rfl⟩ | ⟨m, e, h⟩
  · have hv : v ∈ r.up (slotAt t) (t - 4 * slotAt t) := hv.1
    rw [show t - 4 * slotAt t = 5 by omega] at hv
    exact ((D.round _ hs).locks v hv X hX).imp id fun ⟨E, hE, h⟩ => ⟨E, List.mem_append_left _ hE, h⟩
  · have hv : v ∈ r.up (slotAt t) (t - 4 * slotAt t) := hv.1
    rw [show t - 4 * slotAt t = 4 by omega] at hv
    exact Or.inl (D.stock v _ h1 hs hv L hL)
  · have hvm : v ∈ r.awake m := by have := hv.2 (by omega); rwa [show slotAt t - 1 = m by omega] at this
    rw [e] at h1 hs ⊢
    obtain ⟨c1, c2, c3⟩ := D.counted v m h1 hs hvm
    have down := fun {Y} h hY => (D.round _ hs).down (X := X) (Y := Y) h hY
    left
    rcases h with ⟨L, hL, h⟩ | ⟨L, hL, h⟩ | ⟨w, hw, h⟩ | ⟨R, hR, h⟩
    · exact down h (c1 L hL)
    · exact down h (c2 L hL)
    · exact Or.inr ⟨v, w, hw, h⟩
    · exact down h (c3 R hR)
end Rounds

namespace Shown
variable {head : V → Nat → B} {life g h lo : Nat} (D : Shown k c committee rank Φ dom q r head life g h lo)
include D

/-- What is in the record at some time stays part of what counts. -/
theorem keeps {v C n p t} (hn : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g n) (hnp : n ≤ p) (hC : Kn (wide k c committee rank Φ dom q) q r n C) (hE : C ≤ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v p) (hp : p ≤ slotAt t) (ht : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t)) : C ≤ (q.display r (goldilocks k c committee rank Φ dom q) head).kept v t := by
  have G := D.given
  rcases D.kn_one hn ht hC (D.root_kn (v := v) (t := t) ht (by unfold slotAt; omega)) with h1 | h1
  · exact h1.trans (root_le_orRoot _ _ _)
  exact kept_of G D.notes (Or.inr h1) (rec_stays G D.notes hE (slotAt t) hp (fun h => (G.chain.climbs v _ _ (by unfold slotAt at h ⊢; omega)).trans h1) fun m h3 h4 => D.quiet hn (D.between hn ht (by omega) h4.le) hC)
    fun _ w hw => (D.quiet hn ht hC).2 w (List.mem_append_left _ hw)

/-- What a node confirms at a count, it keeps. -/
theorem keeps_count {v C m t} (hm : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m) (hC : r.Confirms (wide k c committee rank Φ dom q) v m C) (h : m < slotAt t) (ht : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t)) : C ≤ (q.display r (goldilocks k c committee rank Φ dom q) head).kept v t := by
  rcases count_rec D.given D.notes hC with h1 | h1
  · exact (h1.trans (D.given.chain.climbs v _ _ (by unfold slotAt at h; omega))).trans (root_le_orRoot _ _ _)
  · exact D.keeps hm (Nat.le_succ m) (Or.inl ((D.round m hm).confirmed hC)) h1 h ht

/-- What a node confirms early is in its record after the count in this slot. -/
theorem early_rec {v s w C} (hs : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s) (hw : w ∈ q.all v s) (hC : C ≤ w.block) (hr : (Φ v (4 * s + 2)).root ≤ C) : C ≤ (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v s := by
  rcases Nat.lt_or_ge g s with h | h
  swap
  · obtain rfl : s = g := le_antisymm h hs.2.1
    exact D.first hs v w hw C hC hr
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have G := D.given
  have N := D.notes
  have hm : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m := ⟨fun i h1 h2 => hs.1 i h1 (by omega), by omega, by have := D.soon; have := hs.2.2; omega⟩
  refine rec_next G N ?_ hr (D.quiet hm hm (Or.inr ⟨v, w, hw, hC⟩)).1
  exact renews_gets hC (ws := q.all v (m + 1)) (G.chain.stores v _ _ (by omega) (rec_mem G N v m)) (notes_blocks G N) hw fun w' hw' =>
    ⟨(notes_roots G N w' hw').trans hr, one_down G.chain.tree ((G.sound (m + 1) (Nat.le_succ_of_le (D.round m hm).from')).one v v w hw w' hw') hC le_rfl⟩
theorem keeps_early {v s w C t} (hs : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s) (hw : w ∈ q.all v s) (hC : C ≤ w.block) (h : s ≤ slotAt t) (ht : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t)) : C ≤ (q.display r (goldilocks k c committee rank Φ dom q) head).kept v t := by
  have kn : Kn (wide k c committee rank Φ dom q) q r s C := Or.inl (Or.inl (Or.inr ⟨v, w, hw, hC⟩))
  obtain ⟨n, e⟩ := D.given.start ⟨v, w, hw, hC⟩
  have t1 : 4 * s + 2 ≤ t := by unfold slotAt at h; omega
  rcases D.kn_one hs ht kn (D.root_kn (v := v) (t := t) ht (by unfold slotAt; omega)) with h1 | h1
  · exact h1.trans (root_le_orRoot _ _ _)
  · exact D.keeps hs le_rfl kn (D.early_rec hs hw hC ((D.given.chain.climbs v _ _ t1).trans h1)) h ht

theorem reader {v t} (h : (q.display r (goldilocks k c committee rank Φ dom q) head).reads v t) : v ∈ r.up (slotAt t) (t - 4 * slotAt t) := h.1
theorem reader_before {v t n} (h : (q.display r (goldilocks k c committee rank Φ dom q) head).reads v t) (e : slotAt t = n + 1) : v ∈ r.awake n := by
  have := h.2 (by omega)
  rwa [show slotAt t - 1 = n by omega] at this
theorem head_ge {v t C} (hv : (q.display r (goldilocks k c committee rank Φ dom q) head).reads v t) (ht : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t)) (h1 : h ≤ slotAt t) (hC : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor (slotAt t) C ∨ ∃ w ∈ q.all v (slotAt t), C ≤ w.block) : C ≤ head v t :=
  (D.round _ ht).head rfl hv.1 (D.toRounds.live h1 hv ht) hC (D.heads v t hv)
theorem root_le {v t} (hv : (q.display r (goldilocks k c committee rank Φ dom q) head).reads v t) : (Φ v t).root ≤ head v t := root_le_head (D.heads v t hv)

/-- A reader shows what all voted for in the last slot that it counted. -/
theorem shows_all {m v t C} (e : slotAt t = m + 1) (hv : (q.display r (goldilocks k c committee rank Φ dom q) head).reads v t) (ht : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t)) (hm : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m) (hA : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor m C ∨ r.Confirms (wide k c committee rank Φ dom q) v m C) : (q.display r (goldilocks k c committee rank Φ dom q) head).Shows v t C := by
  have T := D.round m hm
  have hc : r.Confirms (wide k c committee rank Φ dom q) v m C := hA.elim (fun h => T.confirms h (D.reader_before hv e)) id
  refine ⟨D.keeps_count hm hc (by omega) ht, D.head_ge hv ht (by have := D.near; have := hm.2.1; omega) (Or.inl ?_)⟩
  exact D.solid_all hm ht (by omega) (T.confirmed hc)

/-- **The output has all that was confirmed**, at a count or early. -/
theorem hasAll : (q.display r (goldilocks k c committee rank Φ dom q) head).HasAll (q.either (q.outcome (wide k c committee rank Φ dom q) r)) life g := by
  intro s u C hs hC v t h1 hv ht h2
  change s < slotAt t at h1
  change s + 1 < slotAt t ∨ _ at h2
  have ht : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t) := ht
  have T := D.round s hs
  have kn : Carried (wide k c committee rank Φ dom q) q r s C ∨ r.Found s C := hC.elim T.confirmed fun ⟨w, hw, h⟩ => Or.inl (Or.inr ⟨u, w, hw, h⟩)
  obtain ⟨m, e⟩ : ∃ m, slotAt t = m + 1 := ⟨slotAt t - 1, by omega⟩
  have hm : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m := D.between hs ht (by omega) (by omega)
  rcases Nat.lt_or_ge s m with h3 | h3
  · exact D.shows_all e hv ht hm (Or.inl (D.solid_all hs hm h3 kn))
  obtain rfl : s = m := by omega
  rcases h2.resolve_left (by omega) with h2 | ⟨w, hw, h2⟩
  · exact D.shows_all e hv ht hs (Or.inr h2)
  · exact ⟨D.keeps_early hs hw h2 (by omega) ht, D.head_ge hv ht (by have := D.near; have := hs.2.1; omega) (Or.inl (D.solid_all hs ht h1 kn))⟩

/-- **What a node confirms early, it shows at once.** -/
theorem atOnce {v s C t} (hs : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g s) (h1 : h ≤ s) (hC : q.Shows v s C) (h2 : s ≤ slotAt t) (hv : (q.display r (goldilocks k c committee rank Φ dom q) head).reads v t) (ht : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t)) : (q.display r (goldilocks k c committee rank Φ dom q) head).Shows v t C := by
  obtain ⟨w, hw, hC⟩ := hC
  refine ⟨D.keeps_early hs hw hC h2 ht, D.head_ge hv ht (h1.trans h2) ?_⟩
  rcases h2.lt_or_eq with h3 | h3
  · exact Or.inl (D.solid_all hs ht h3 (Or.inl (Or.inr ⟨v, w, hw, hC⟩)))
  · exact Or.inr ⟨w, h3 ▸ hw, hC⟩

/-- **The output is live.** -/
theorem live' : (q.display r (goldilocks k c committee rank Φ dom q) head).Live (q.either (q.outcome (wide k c committee rank Φ dom q) r)) life g := by
  intro s p Q h1 h2 _ v t h4 h5 h6
  change s + 1 < slotAt t at h4
  have h6 : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t) := h6
  obtain ⟨n, e⟩ : ∃ n, slotAt t = n + 1 := ⟨slotAt t - 1, by omega⟩
  have hn : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g n := D.between h1 h6 (by omega) (by omega)
  have conf : r.Confirms (wide k c committee rank Φ dom q) v n Q.block := (round_claims D.round).2.2 s p Q h1 h2 trivial n (by omega) (fun i a b => h6.1 i (by have := h1.2.1; omega) (by omega)) v (D.reader_before h5 e)
  exact D.shows_all e h5 h6 hn (Or.inr conf)

/-- Where a block comes from that node `u` shows at time `t`. -/
@[expose] def _root_.Consensus.Layers.Optimistic.Src (P : Parts V B) (Φ : V → Nat → Limits B) (q : Quick V B) (r : Run V B) (u : V) (t : Nat) (C : B) : Prop :=
  C ≤ (Φ u t).root ∨ (r.outcome P).AllVoteFor (slotAt t) C ∨ (∃ w ∈ q.all u (slotAt t), C ≤ w.block) ∨ t = 4 * slotAt t + 5 ∧ ∃ w ∈ q u (slotAt t + 1) 1, C ≤ w.block

theorem src_kn {u t C} (ht : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t)) (hC : Src (wide k c committee rank Φ dom q) Φ q r u t C) : Kn (wide k c committee rank Φ dom q) q r (slotAt t) C := by
  rcases hC with hC | hC | ⟨w, hw, hC⟩ | ⟨-, w, hw, hC⟩
  · exact Or.inl (Or.inl ((D.round _ ht).down hC ((D.round _ ht).root u t (by unfold slotAt; omega))))
  · exact Or.inl (Or.inl (Or.inl hC))
  · exact Or.inl (Or.inl (Or.inr ⟨u, w, hw, hC⟩))
  · exact Or.inr ⟨u, w, List.mem_append_left _ hw, hC⟩

/-- A part of what counts comes from there, if the record is from settled slots. -/
theorem src_of {u t C} (ht : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t)) (hC : C ≤ (q.display r (goldilocks k c committee rank Φ dom q) head).kept u t)
    (old : (q.display r (goldilocks k c committee rank Φ dom q) head).kept u t = (q.display r (goldilocks k c committee rank Φ dom q) head).record u t → ∀ j ≤ slotAt t, r.Confirms (wide k c committee rank Φ dom q) u j ((q.display r (goldilocks k c committee rank Φ dom q) head).record u t) ∨ (∃ w ∈ q.all u j, (q.display r (goldilocks k c committee rank Φ dom q) head).record u t = w.block) → (q.outcome (wide k c committee rank Φ dom q) r).Settled life g j) : Src (wide k c committee rank Φ dom q) Φ q r u t C := by
  rcases orRoot_cases (r.has u t) (Φ u t).root ((q.display r (goldilocks k c committee rank Φ dom q) head).record u t) with ⟨-, e⟩ | ⟨-, e⟩
  swap
  · exact Or.inl (hC.trans (le_of_eq e))
  have old := old e
  have hC : C ≤ (q.display r (goldilocks k c committee rank Φ dom q) head).record u t := hC.trans (le_of_eq e)
  have base : (q.display r (goldilocks k c committee rank Φ dom q) head).record u t = (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) u (slotAt t) → Src (wide k c committee rank Φ dom q) Φ q r u t C := fun e => by
    rw [e] at hC old
    rcases rec_from D.given D.notes u (slotAt t) with h1 | ⟨j, hj, h1⟩ | ⟨j, hj, w, hw, h1⟩
    · exact Or.inl ((hC.trans h1.le).trans bot_le)
    · have hs := old j hj.le (Or.inl h1)
      exact Or.inr (Or.inl (D.solid_all hs ht hj ((D.round j hs).confirmed (Run.closed D.given.chain _ _ _ _ h1 hC))))
    · have hs := old j hj (Or.inr ⟨w, hw, h1⟩)
      rcases hj.lt_or_eq with h2 | h2
      · exact Or.inr (Or.inl (D.solid_all hs ht h2 (Or.inl (Or.inr ⟨u, w, hw, hC.trans h1.le⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨w, h2 ▸ hw, hC.trans h1.le⟩))
  by_cases h1 : t = 4 * slotAt t + 5
  · have e' : (q.display r (goldilocks k c committee rank Φ dom q) head).record u t = q.renews r u (slotAt t + 1) 1 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) u (slotAt t)) := (disp_record u t).trans (ite_eq_left h1)
    rcases renews_from (has := r.has u (4 * (slotAt t + 1) + 2)) (ws := q u (slotAt t + 1) 1) (E := (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) u (slotAt t)) with h2 | ⟨w, hw, h2⟩
    · exact base (e'.trans h2)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, w, hw, hC.trans (e'.trans h2).le⟩))
  · exact base ((disp_record u t).trans (ite_eq_right h1))

/-- The same reader keeps what counts. -/
theorem kept_later {u t t' C} (htt : t ≤ t') (ht : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t)) (ht' : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t')) (kn : Kn (wide k c committee rank Φ dom q) q r (slotAt t) C) (hC : C ≤ (q.display r (goldilocks k c committee rank Φ dom q) head).kept u t) : C ≤ (q.display r (goldilocks k c committee rank Φ dom q) head).kept u t' := by
  have G := D.given
  have N := D.notes
  have climbs := G.chain.climbs
  have hroot : ∀ {s}, (Φ u s).root ≤ (q.display r (goldilocks k c committee rank Φ dom q) head).kept u s := root_le_orRoot _ _ _
  rcases htt.eq_or_lt with rfl | hlt
  · exact hC
  rcases D.kn_one ht ht' kn (D.root_kn (v := u) (t := t') ht' (by unfold slotAt; omega)) with h1 | h1
  · exact h1.trans hroot
  rcases orRoot_cases (r.has u t) (Φ u t).root ((q.display r (goldilocks k c committee rank Φ dom q) head).record u t) with ⟨-, e⟩ | ⟨-, e⟩
  swap
  · exact ((hC.trans (le_of_eq e)).trans (climbs u _ _ htt)).trans hroot
  have hC : C ≤ (q.display r (goldilocks k c committee rank Φ dom q) head).record u t := hC.trans (le_of_eq e)
  by_cases h2 : t = 4 * slotAt t + 5
  · have hC : C ≤ q.renews r u (slotAt t + 1) 1 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) u (slotAt t)) := hC.trans ((disp_record u t).trans (ite_eq_left h2)).le
    have hn : slotAt t + 1 ≤ slotAt t' := by unfold slotAt at h2 ⊢; omega
    have hr : (Φ u (4 * slotAt t + 6)).root ≤ C := (climbs u _ _ (by omega)).trans h1
    refine D.keeps ht (Nat.le_succ _) kn (rec_next G N ?_ hr (D.quiet ht ht kn).1) hn ht'
    have hE : (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) u (slotAt t) ∈ r.has u (4 * (slotAt t + 1) + 2) := G.chain.stores u _ _ (by omega) (rec_mem G N u _)
    have e' : q.renews r u (slotAt t + 1) 2 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) u (slotAt t)) = renews (r.has u (4 * (slotAt t + 1) + 2)) (q u (slotAt t + 1) 2) (renews (r.has u (4 * (slotAt t + 1) + 2)) (q u (slotAt t + 1) 1) ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) u (slotAt t))) := List.foldl_append
    rw [e']
    exact renews_keeps (renews_mem hE fun w hw => notes_blocks G N w (List.mem_append_left _ hw)) (fun w hw => notes_blocks G N w (List.mem_append_right _ hw)) hC fun w hw =>
      ⟨(notes_roots G N w (List.mem_append_right _ hw)).trans hr, (D.quiet ht ht kn).2 w (List.mem_append_right _ hw)⟩
  · exact D.keeps ht le_rfl kn (hC.trans ((disp_record u t).trans (ite_eq_right h2)).le) (by unfold slotAt; omega) ht'

/-- **The output is safe**, if what is shown comes from settled slots. -/
theorem safe {first : Nat} (hf : h ≤ first) (src : ∀ u t C, first ≤ slotAt t → (q.display r (goldilocks k c committee rank Φ dom q) head).reads u t → (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t) → (q.display r (goldilocks k c committee rank Φ dom q) head).Shows u t C → Src (wide k c committee rank Φ dom q) Φ q r u t C) :
    (q.display r (goldilocks k c committee rank Φ dom q) head).Safe (q.either (q.outcome (wide k c committee rank Φ dom q) r)) life g first := by
  intro u t C h1 h2 h3 h4
  have h3 : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t) := h3
  have hs := src u t C h1 h2 h3 h4
  have kn := D.src_kn h3 hs
  refine ⟨fun v t' C' h5 h6 h7 h8 => D.kn_one h3 h7 kn (D.src_kn h7 (src v t' C' h5 h6 h7 h8)), fun t' h5 h6 h7 => ?_, fun v t' h5 h6 h7 => ?_⟩
  · have h7 : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t') := h7
    rcases h5.eq_or_lt with rfl | hlt
    · exact h4
    have hle : slotAt t ≤ slotAt t' := by unfold slotAt; omega
    refine ⟨D.kept_later h5 h3 h7 kn h4.1, ?_⟩
    have head : (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor (slotAt t') C ∨ (∃ w ∈ q.all u (slotAt t'), C ≤ w.block) → C ≤ head u t' := D.head_ge h6 h7 ((hf.trans h1).trans hle)
    rcases hs with hs | hs | ⟨w, hw, hs⟩ | ⟨e, w, hw, hs⟩
    · exact (hs.trans (D.given.chain.climbs u _ _ h5)).trans (D.root_le h6)
    · exact head (Or.inl (hle.lt_or_eq.elim (fun h => D.solid_all h3 h7 h (Or.inl (Or.inl hs))) fun h => h ▸ hs))
    · rcases hle.lt_or_eq with h | h
      · exact head (Or.inl (D.solid_all h3 h7 h (Or.inl (Or.inr ⟨u, w, hw, hs⟩))))
      · exact head (Or.inr ⟨w, h ▸ hw, hs⟩)
    · have hn : slotAt t + 1 ≤ slotAt t' := by unfold slotAt at e ⊢; omega
      rcases hn.lt_or_eq with h | h
      · exact head (Or.inl (D.kn_all h3 h7 h kn))
      · exact head (Or.inr ⟨w, h ▸ List.mem_append_left _ hw, hs⟩)
  · have h7 : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g (slotAt t') := h7
    have h5 : slotAt (t + 1) + 1 < slotAt t' := h5
    have hle : slotAt t ≤ slotAt (t + 1) := by unfold slotAt; omega
    obtain ⟨m, e⟩ : ∃ m, slotAt t' = m + 1 := ⟨slotAt t' - 1, by omega⟩
    have hm : (q.outcome (wide k c committee rank Φ dom q) r).Settled life g m := D.between h3 h7 (by omega) (by omega)
    refine D.shows_all e h6 h7 hm (Or.inl ?_)
    rcases hs with hs | hs | ⟨w, hw, hs⟩ | ⟨e', -⟩
    · exact D.solid_all h3 hm (by omega) (Or.inl ((D.round _ h3).down hs ((D.round _ h3).root u t (by unfold slotAt; omega))))
    · exact D.solid_all h3 hm (by omega) (Or.inl (Or.inl hs))
    · exact D.solid_all h3 hm (by omega) (Or.inl (Or.inr ⟨u, w, hw, hs⟩))
    · exact D.kn_all h3 hm (by unfold slotAt at *; omega) kn
end Shown

/-! ## From a good start -/

/-- A slot of a run from a good start is a round. -/
theorem Slot.round {s : Nat} (T : Slot k c committee rank Φ dom q r s) : Round k c committee rank Φ dom q r s := by
  have T' : Turn k c committee rank Φ dom q r s := ⟨T.toGiven, Nat.zero_le s, T.good, T.arrive⟩
  obtain ⟨qr, hq, -⟩ := T'.reading
  have clear : ∀ C, (∀ X, Carried (wide k c committee rank Φ dom q) q r s X → OneChain C X) → Clear Φ dom (wide k c committee rank Φ dom q) r (s + 1) C := fun C hC => hq ▸ qr.isClear _ _ (T.uncontested hC)
  refine ⟨T', fun v t h => T.root_carried h, clear, fun C hC w hw hW => ((clear C hC).2 w s rfl (T.chain.before s 4 5 (by omega) hw)).2 (T.ready hw) hW,
    fun v t h E hE hall => T.law.free v (s + 1) t h E hE fun u i hi X hX => hall X (T.holds_carried (by omega) hX), fun w hw X hX => ?_, fun w hw X hX => ?_, fun w hw X hX => ?_⟩
  · rcases binds_from hX with ⟨Y, hY, h⟩ | ⟨h, -⟩
    · exact T.down h (T.holds_carried le_rfl hY)
    · change 4 * s + 4 = 4 * s + 5 at h; omega
  · rcases binds_from hX with ⟨Y, hY, h⟩ | ⟨-, h⟩
    · exact Or.inl (T.down h (T.holds_carried le_rfl hY))
    · exact Or.inr h
  · rcases vetoes_from hX with ⟨Y, hY, h⟩ | h
    · exact Or.inl (T.down h (T.holds_carried le_rfl hY))
    · exact Or.inr h

theorem rounds_start (G : Given k c committee rank Φ dom q r) (N : Notes Φ q r) : Rounds k c committee rank Φ dom q r k 0 0 := by
  have sl : ∀ s, (q.outcome (wide k c committee rank Φ dom q) r).Settled k 0 s → Slot k c committee rank Φ dom q r s := fun s hs => G.slot fun i h => hs.1 i (by omega) h
  have held : ∀ {v i s} {L : Lock B}, (q.outcome (wide k c committee rank Φ dom q) r).Settled k 0 s → i ≤ s → L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v i).all → Carried (wide k c committee rank Φ dom q) q r s L.block := fun hs hi hL => (sl _ hs).holds_carried hi (Or.inl ⟨_, hL, rfl⟩)
  refine ⟨G, N, fun s hs => (sl s hs).round, fun v s _ hs _ L hL => held hs le_rfl hL, fun v m _ hs _ => ⟨fun L hL => ?_, fun L hL => held hs (Nat.le_succ m) (Or.inl (Or.inr hL)), fun R hR => Or.inl ((sl _ hs).before m (Nat.lt_succ_self m) R (Or.inl ⟨v, R, hR, le_rfl⟩))⟩, by omega, Or.inl rfl⟩
  obtain ⟨M, hM, h2, -⟩ := after_older L hL
  exact (sl _ hs).down h2 (held hs (Nat.le_succ m) (Or.inl (Or.inl hM)))

theorem shown_start (G : Given k c committee rank Φ dom q r) (N : Notes Φ q r) {head : V → Nat → B} (hh : ∀ v t, (q.display r (goldilocks k c committee rank Φ dom q) head).reads v t → Today.HeadFrom rank r Φ (liveAt k c committee Φ q r (goldilocks k c committee rank Φ dom q) v t) v t (head v t)) :
    Shown k c committee rank Φ dom q r head k 0 0 := by
  refine ⟨rounds_start G N, hh, fun _ v w hw => ?_⟩
  unfold Quick.all at hw
  rw [G.rule.start, G.rule.start] at hw
  exact (List.not_mem_nil hw).elim

end

/-! ## What a run gives -/

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {rank : B → Nat}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B}

/-- Among the votes of a write is one for a block that the node knows. -/
theorem write_vote {lo : Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} (G : Given k c committee rank Φ dom q r lo) {v s} {w : Write V B} (hw : w ∈ q.all v (s + 1)) : ∃ x ∈ w.votes.resolved, w.block ≤ x.2 := by
  have h3 := (quick_allowed G.rule w hw).2
  obtain ⟨x, Y, hY, hLY⟩ : (backers w.votes w.block).Nonempty := by
    by_contra hn
    unfold ThreeQuarters at h3
    rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.empty_inter] at h3
    have h4 : 3 * (committee (s + 1)).ncard ≤ 4 * (∅ : Set V).ncard := h3
    have := G.peopled (s + 1)
    rw [Set.ncard_empty] at h4
    omega
  exact ⟨(x, Y), hY, hLY⟩

theorem notes (hr : Ruled k c committee rank r.domain r f justified K honest q) {lo : Nat} (G : Given k c committee rank (lim f K) r.domain q r lo) : Notes (lim f K) q r := by
  refine ⟨hr.tied.genesis, fun v s d hd w hw => ?_, fun v s d hd w hw => ?_⟩
  · obtain ⟨M, hM, -, e⟩ := hr.moments v s d hd w hw
    have hw' : w ∈ q.all v s := List.mem_append.2 (hd.imp (by rintro rfl; exact hw) (by rintro rfl; exact hw))
    obtain ⟨n, rfl⟩ := G.start ⟨v, w, hw', le_rfl⟩
    obtain ⟨x, hx, h⟩ := write_vote G hw'
    rw [e] at hx
    exact hM.blocks.2 (hM.below _ hx.2.1 _ h)
  · obtain ⟨M, hM, e, -⟩ := hr.moments v s d hd w hw
    rw [e]
    exact hM.climbs.2
end

/-! ## After a renewal -/

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

/-- A block that is carried is known at each write of the slot: among the votes is one for it. -/
theorem Turn.write_knows {s lo : Nat} (T : Turn k c committee rank Φ dom q r s lo) {v X} {w : Write V B} (hw : w ∈ q.all v s) (hX : Carried (wide k c committee rank Φ dom q) q r s X) : ∃ x ∈ w.votes.resolved, X ≤ x.2 := by
  obtain ⟨n, rfl⟩ := T.start ⟨v, w, hw, le_rfl⟩
  have h3 := (quick_allowed T.rule w hw).2
  have g := T.rule.genuine v _ w hw
  rcases hX with hX | ⟨v', w', hw', hX⟩
  · obtain ⟨x, hx, -, h⟩ := quarters_voter (r := r) T.counts (w := ⟨w.block, ⟨w.votes.resolved, w.votes.resolved, 0⟩, w.limits⟩) ⟨subset_rfl, fun x X h => g.2 x X (g.1 h)⟩ (T.few' _ T.from') h3
    exact ⟨_, h, hX x hx⟩
  · have h4 := (quick_allowed T.rule w' hw').2
    have g' := T.rule.genuine v' _ w' hw'
    have h5 := quarters_share T.counts h3 h4
    obtain ⟨x, ⟨⟨⟨Y, hY, -⟩, ⟨Z, hZ, h7⟩⟩, -⟩, hn⟩ : ∃ x ∈ backers w.votes w.block ∩ backers w'.votes w'.block ∩ committee (n + 1), x ∉ r.others (n + 1) \ r.voters (n + 1) := by
      by_contra hn
      push Not at hn
      have := T.counts.mono (n + 1) _ (r.others (n + 1) \ r.voters (n + 1)) fun x hx => hn x hx
      have := T.few' (n + 1) T.from'
      omega
    have a := g.2 _ _ (g.1 hY)
    have b := g'.2 _ _ (g'.1 hZ)
    have hv : x ∈ r.voters (n + 1) := by_contra fun h => hn ⟨a.1.resolve_left h, h⟩
    exact ⟨(x, Y), hY, hX.trans (h7.trans (((b.2 hv).trans (a.2 hv).symm).le))⟩

/-- A new lock stays where it is through the writes, if none of them rules its block out. -/
theorem writes_new_keep {e : Fresh B} {s : Nat} {D : B} : ∀ {ws : List (Write V B)} {S : Stock B}, ((∃ L ∈ S.new, L.block = D) ∨ ∃ w ∈ ws, w.block = D) → (∀ w ∈ ws, w.limits.Fits D) →
    ∃ L ∈ (ws.foldl (Stock.write e s) S).new, L.block = D
  | [], _, h, _ => h.elim id fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim
  | w :: ws, S, h, hf => by
    have h0 := hf w List.mem_cons_self
    refine writes_new_keep (ws := ws) (S := S.write e s w) ?_ fun w' h' => hf w' (List.mem_cons_of_mem _ h')
    rcases h with ⟨L, hL, rfl⟩ | ⟨w', hw', rfl⟩
    · obtain ⟨M, hM, h1, -⟩ := store_keeps hL h0
      exact Or.inl ⟨M, Or.inl hM, h1⟩
    · rcases List.mem_cons.1 hw' with rfl | hw'
      · exact let ⟨M, hM, h1, _⟩ := put_keeps (e := e) (H := {⟨"fast", w'.block, _⟩}) rfl h0; Or.inl ⟨M, Or.inr hM, h1⟩
      · exact Or.inr ⟨w', hw', rfl⟩
end

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {rank : B → Nat}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B}

namespace Setting
variable (S : Setting k c g H committee rank r.domain r f justified K honest q)
include S

section
variable {i : Nat} (T : Turn k c committee rank (lim f K) r.domain q r i g) (hF : Fol k c H committee rank r.domain r f K q i) {N : B} (hN : H < f.height N) (cN : Carried (wide k c committee rank (lim f K) r.domain q) q r i N)
include T hF hN cN

/-- At any moment of the slot a node's limits allow each carried block that it knows, if it knows the block of the renewal. -/
theorem fits_known {M : Known B} {v t D} (A : Knowing f justified r M v t) (ht : t ≤ 4 * (i + 1) + 1) (hD : Carried (wide k c committee rank (lim f K) r.domain q) q r i D) (h1 : D ∈ M.chains) (h2 : N ∈ M.chains) : (M.limits f).Fits D := by
  have high : ∀ {C}, H < f.height C → C ∈ M.chains → Carried (wide k c committee rank (lim f K) r.domain q) q r i C → (M.limits f).Fits C := fun hC hk cC => by
    have := S.fits_at T hF A ht hk hC (fun X hX => T.carried_one cC hX) (D := Set.univ) trivial fun _ _ _ => trivial
    rwa [inside_univ] at this
  by_cases hh : H < f.height D
  · exact high hh h1 hD
  have hle : D ≤ N := (T.carried_one hD cN).resolve_right fun h => by have := S.runs.tied.grows _ _ h; omega
  have hro : OneChain D M.root := (S.root_at T hF A (by omega)).elim (T.carried_one hD) fun h => T.chain.tree _ _ N hle (h.2 N hN)
  rcases high hN h2 cN with ⟨-, W, hW, h3⟩ | h3
  · exact hro.symm.imp (fun h => ⟨h, W, hW, hle.trans h3⟩) id
  · exact Or.inr (hle.trans h3)

/-- **What a node confirmed early in the slot stops the count of the slot before**, if this is against it. -/
theorem early_veto {m v} {w : Write V B} (e : i = m + 1) (hw : w ∈ q.all v (m + 1)) : ∃ X ∈ (wide k c committee rank (lim f K) r.domain q).vetoes r v m, X = w.block := by
  classical
  subst e
  have G := S.given
  have cw : Carried (wide k c committee rank (lim f K) r.domain q) q r (m + 1) w.block := Or.inr ⟨v, w, hw, le_rfl⟩
  -- each write knows both blocks
  have at' : ∀ d, d = 1 ∨ d = 2 → ∀ w' ∈ q v (m + 1) d, ∃ M, Knowing f justified r M v (4 * (m + 1) + d) ∧ w'.limits = M.limits f ∧ w.block ∈ M.chains ∧ N ∈ M.chains := by
    intro d hd w' hw'
    have hw'' : w' ∈ q.all v (m + 1) := List.mem_append.2 (hd.imp (by rintro rfl; exact hw') (by rintro rfl; exact hw'))
    obtain ⟨M, hM, e, e'⟩ := S.runs.moments v (m + 1) d hd w' hw'
    have mem : ∀ {X}, Carried (wide k c committee rank (lim f K) r.domain q) q r (m + 1) X → X ∈ M.chains := fun hX => by
      obtain ⟨x, hx, h⟩ := T.write_knows hw'' hX
      rw [e'] at hx
      exact hM.below _ hx.2.1 _ h
    exact ⟨M, ⟨hM.blocks.2, hM.below, hM.root, hM.pair⟩, e, mem cw, mem cN⟩
  have fw : ∀ d, d = 1 ∨ d = 2 → ∀ w' ∈ q v (m + 1) d, w'.limits.Fits w.block := fun d hd w' hw' => by
    obtain ⟨M, hM, e, h1, h2⟩ := at' d hd w' hw'
    rw [e]
    exact S.fits_known T hF hN cN hM (by omega) cw h1 h2
  have full : ∀ t, 4 * (m + 1) ≤ t → t ≤ 4 * (m + 1) + 2 → w.block ∈ r.has v t → N ∈ r.has v t → (lim f K v t).Fits w.block := fun t _ h2 h3 h4 =>
    S.fits_known T hF hN cN (S.knowing v t) (by omega) cw ((S.runs.tied.same v t).symm ▸ h3) ((S.runs.tied.same v t).symm ▸ h4)
  have there : w.block ∈ r.has v (4 * m + 6) ∧ N ∈ r.has v (4 * m + 6) := by
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨M, hM, -, h1, h2⟩ := at' 1 (Or.inl rfl) w h
      exact ⟨G.chain.stores v _ _ (by omega) (hM.sub h1), G.chain.stores v _ _ (by omega) (hM.sub h2)⟩
    · obtain ⟨M, hM, -, h1, h2⟩ := at' 2 (Or.inr rfl) w h
      exact ⟨hM.sub h1, hM.sub h2⟩
  obtain ⟨L, hL, hb⟩ : ∃ L ∈ (atCount k c committee (lim f K) q r v m).new, L.block = w.block := by
    refine writes_new_keep ?_ (fw 2 (Or.inr rfl))
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨L, hL, hb⟩ : ∃ L ∈ (q.ready (Fresh.fast k c) v m (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c) q twoProposals r v m)).new, L.block = w.block := writes_new_keep (Or.inr ⟨w, h, rfl⟩) (fw 1 (Or.inl rfl))
      left
      change ∃ L ∈ (if v ∈ r.up m 5 then _ else _ : Stock B).new, _
      split
      · obtain ⟨M, hM, -, h1, h2⟩ := at' 1 (Or.inl rfl) w h
        obtain ⟨L', hL', h3, -⟩ := store_keeps (l := lim f K v (4 * m + 5)) hL (hb ▸ full (4 * m + 5) (by omega) (by omega) (hM.sub h1) (hM.sub h2))
        exact ⟨L', hL', h3.trans hb⟩
      · exact ⟨L, hL, hb⟩
    · exact Or.inr ⟨w, h, rfl⟩
  obtain ⟨L', hL', h3, -⟩ := store_keeps (l := lim f K v (4 * m + 6)) hL (hb ▸ full (4 * m + 6) (by omega) (by omega) there.1 there.2)
  exact ⟨_, ⟨L', Or.inr hL', rfl⟩, h3.trans hb⟩
end

variable {a j : Nat} {N : B} (hN : Renewal H k committee r f q a j N)
include hN

theorem rounds_renewal (gd : ∀ i, g ≤ i → i ≤ a → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i) :
    Rounds k c committee rank (lim f K) r.domain q r 1 a (a + 1) g := by
  have G := S.given
  have hja : j ≤ a := hN.time.elim (·.le) fun h => h.1.le
  have hgj := S.age hN.high hN.firm
  have good : ∀ {s}, (q.outcome (wide k c committee rank (lim f K) r.domain q) r).Settled 1 a s → ∀ i, g ≤ i → i ≤ s → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i :=
    fun hs i h1 h2 => (Nat.le_total i a).elim (gd i h1) fun h => hs.1 i h h2
  have R : ∀ s, (q.outcome (wide k c committee rank (lim f K) r.domain q) r).Settled 1 a s → Round k c committee rank (lim f K) r.domain q r s g := fun s hs => S.round hN hs.2.1 (good hs)
  refine ⟨G, notes S.runs G, R, fun v s h1 hs hv L hL => S.held_car hN (by omega) (good hs) hv L hL, fun v m h1 hs hvm => ?_, le_rfl, Or.inr le_rfl⟩
  have hm : (q.outcome (wide k c committee rank (lim f K) r.domain q) r).Settled 1 a m := ⟨fun i a b => hs.1 i a (by omega), by omega, by omega⟩
  have Tm := R m hm
  have next : ∀ {Y}, Carried (wide k c committee rank (lim f K) r.domain q) q r m Y ∨ r.Found m Y → Carried (wide k c committee rank (lim f K) r.domain q) q r (m + 1) Y := fun hY => Or.inl (Tm.next hY)
  refine ⟨fun L hL => ?_, fun L hL => ?_, fun R' hR => next (Or.inr ⟨v, R', hR, le_rfl⟩)⟩
  · -- an older lock at the vote before
    have hF' : ∀ i, g ≤ i → i ≤ m → Fol k c H committee rank r.domain r f K q i := fun i _ h => S.fol i fun i' h1 h2 => good hm i' h1 (by omega)
    have hv5 := G.chain.before m 5 6 (by omega) hvm
    have aw : ∀ i, g ≤ i → i ≤ m → v ∈ r.up i 5 := fun i h1 h2 => h2.lt_or_eq.elim (S.stayed m (fun i h1 h2 => good hm i h1 h2.le) v (G.chain.before m 4 5 (by omega) hv5) i h1) fun h => h ▸ hv5
    have one := S.lock_one (by omega) hN.high hN.firm (good hm) hF' aw L hL
    obtain ⟨M, hM, h2, -⟩ := after_older L hL
    obtain ⟨-, i, h3, -, h4⟩ := stock_firm (way := Way.walk rank) hM
    refine next (Or.inl ?_)
    by_cases hh : H < f.height L.block
    · exact Or.inl (hF' m (by omega) le_rfl i h3 _ hh (h4.down h2))
    · have hle : L.block ≤ N := one.resolve_left fun h => by have := S.runs.tied.grows _ _ h; have := hN.high; omega
      refine Tm.down hle ?_
      rcases hja.trans hm.2.1 |>.lt_or_eq with h5 | h5
      · exact Or.inl (hF' m (by omega) le_rfl j h5 N hN.high hN.firm)
      · exact hN.time.elim (fun h => absurd h (by omega)) fun h' => Or.inr (by rw [show m = a by omega]; exact h'.2)
  · obtain ⟨x, hx, h1, -⟩ := (stock_own m).2 L hL
    exact next (Or.inl (Or.inr ⟨v, x, hx, h1⟩))

theorem shown_renewal {head : V → Nat → B} (gd : ∀ i, g ≤ i → i ≤ a → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i)
    (hh : ∀ v t, (q.display r (goldilocks k c committee rank (lim f K) r.domain q) head).reads v t → Today.HeadFrom rank r (lim f K) (liveAt k c committee (lim f K) q r (goldilocks k c committee rank (lim f K) r.domain q) v t) v t (head v t)) :
    Shown k c committee rank (lim f K) r.domain q r head 1 a (a + 1) g := by
  have G := S.given
  have hgj := S.age hN.high hN.firm
  have good : ∀ {s}, (q.outcome (wide k c committee rank (lim f K) r.domain q) r).Settled 1 a s → ∀ i, g ≤ i → i ≤ s → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i :=
    fun hs i h1 h2 => (Nat.le_total i a).elim (gd i h1) fun h => hs.1 i h h2
  have D := S.rounds_renewal hN gd
  have R := D.round
  refine ⟨D, hh, fun hs v w hw C hC hr => ?_⟩
  · -- what was confirmed early in the slot of the renewal
    obtain ⟨m, rfl⟩ := G.start ⟨v, w, hw, hC⟩
    have T := R _ hs
    have NN := notes S.runs G
    have hF : Fol k c H committee rank r.domain r f K q (m + 1) := S.fol _ fun i h1 h2 => good hs i h1 h2.le
    have cN : Carried (wide k c committee rank (lim f K) r.domain q) q r (m + 1) N := hN.time.elim (fun h => Or.inl (hF j h N hN.high hN.firm)) fun h => Or.inr h.2
    obtain ⟨X, hX, e⟩ := S.early_veto T.toTurn hF hN.high cN rfl hw
    subst e
    have hr' : (lim f K v (4 * m + 6)).root ≤ w.block := hr.trans hC
    have hE := early_mem G NN (rec_mem G NN v m)
    have h1 : w.block ≤ q.renews r v (m + 1) 2 (r.record (goldilocks k c committee rank (lim f K) r.domain q) v m (q.renews r)) :=
      renews_gets le_rfl (ws := q.all v (m + 1)) (G.chain.stores v _ _ (by omega) (rec_mem G NN v m)) (notes_blocks G NN) hw fun w' hw' => ⟨(notes_roots G NN w' hw').trans hr', (G.sound (m + 1) T.from').one v v w hw w' hw'⟩
    refine hC.trans ?_
    rcases rec_cases G NN v m with ⟨-, e⟩ | ⟨R', hR, ⟨-, e⟩ | ⟨hv, e⟩⟩ <;> rw [e]
    · exact h1
    · exact h1
    · exact renew_keeps hE h1 hr' (hv _ hX).symm
end Setting

/-- **Recovery of the output.** -/
theorem outputRecovers : OutputRecovers V B k c := by
  intro committee rank r f justified K honest q head g H a Φ P o d hr some few hh off hren
  have S : Setting k c g H committee rank r.domain r f justified K honest q := ⟨hr.ruled, given_from hr (fun s => (Set.ncard_pos (Set.toFinite _)).2 (some s)) few, off, hren.stayed, hren.old⟩
  obtain ⟨j, N, hN⟩ := renewal_of (k := k) (c := c) (committee := committee) (way := Way.walk rank) (Φ := fun v t => (K v t).limits f) (dom := r.domain) (q := q) (r := r) (f := f) (H := H) hren.raised
  have D : Shown k c committee rank (lim f K) r.domain q r head 1 a (a + 1) g := S.shown_renewal hN hren.good hh
  refine ⟨⟨D.hasAll, D.live', fun p X hX => D.safe (by have := hX.1.2.1; omega) fun u t C h1 h2 h3 h4 => ?_⟩, fun v s C hs hC t h1 h2 h3 => ?_⟩
  · obtain ⟨hp, hall, hnew⟩ := hX
    obtain ⟨m, e⟩ : ∃ m, slotAt t = m + 1 := ⟨slotAt t - 1, by omega⟩
    have hm := D.between hp h3 (by omega) (show m ≤ slotAt t by omega)
    -- the last count, or a write, gave the node the new block
    have hXk : X ≤ (q.display r (goldilocks k c committee rank (lim f K) r.domain q) head).kept u t := by
      rcases hall m (by omega) (fun i a b => hm.1 i (by have := hp.2.1; omega) b) u (D.reader_before h2 e) with h | ⟨w, hw, h⟩
      · exact D.keeps_count hm h (by omega) h3
      · exact D.keeps_early hm hw h (by omega) h3
    refine D.src_of h3 h4.1 fun e' i hi ho => D.between hp h3 (hnew u i ?_) hi
    rw [e'] at hXk
    exact ho.imp (fun h => Run.closed D.given.chain _ _ _ _ h hXk) fun ⟨w, hw, h⟩ => ⟨w, hw, hXk.trans h.le⟩
  · have st : ∀ {n}, o.Settled 1 (a + 1) n → o.Settled 1 a n := fun {n} hs => ⟨fun i h1 h2 => (Nat.lt_or_ge i (a + 1)).elim (fun h => hren.good i (by
      have := S.age hN.high hN.firm
      have := hN.time
      omega) (by omega)) fun h => hs.1 i h h2, by have := hs.2.1; omega, by have := hs.2.1; omega⟩
    exact D.atOnce (st hs) hs.2.1 hC h1 h2 (st h3)
end

/-! ## Through an outage -/

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

theorem Shown.survives {head : V → Nat → B} (D : Shown k c committee rank Φ dom q r head k 0 0) : (q.display r (goldilocks k c committee rank Φ dom q) head).Survives (q.either (q.outcome (wide k c committee rank Φ dom q) r)) k k := by
  intro m e u t₀ C O h1 h2
  have O : (q.outcome (wide k c committee rank Φ dom q) r).Outage k k m e := ⟨O.before, O.last, O.short, O.binds, O.stayed⟩
  have G := D.given
  have N := D.notes
  have h := G.chain
  have ht := h.tree
  have short := O.short
  have k2 := O.binds
  have h1 : slotAt (t₀ + 1) + 1 + k ≤ m := h1
  have hle : slotAt t₀ ≤ slotAt (t₀ + 1) := by unfold slotAt; omega
  have settled : ∀ i < m, (q.outcome (wide k c committee rank Φ dom q) r).Settled k 0 i := fun i hi => ⟨fun j _ b => O.before j (by omega), Nat.zero_le i, Or.inl rfl⟩
  -- the block was solid early enough
  obtain ⟨s₀, hs, hC⟩ : ∃ s₀, s₀ + k + 1 ≤ m ∧ (Carried (wide k c committee rank Φ dom q) q r s₀ C ∨ r.Found s₀ C) := by
    have st := settled (slotAt t₀) (by omega)
    have hs := D.src_of st h2.1 fun _ i hi _ => settled i (by omega)
    rcases hs with hs | hs | ⟨w, hw, hs⟩ | ⟨e', w, hw, hs⟩
    · exact ⟨slotAt t₀, by omega, Or.inl ((D.round _ st).down hs ((D.round _ st).root u t₀ (by unfold slotAt; omega)))⟩
    · exact ⟨slotAt t₀, by omega, Or.inl (Or.inl hs)⟩
    · exact ⟨slotAt t₀, by omega, Or.inl (Or.inr ⟨u, w, hw, hs⟩)⟩
    · exact ⟨slotAt t₀ + 1, by unfold slotAt at *; omega, Or.inl (Or.inr ⟨u, w, List.mem_append_left _ hw, hs⟩)⟩
  obtain ⟨all, thr, armed⟩ := G.outage_solid O hs hC
  obtain ⟨qr, hq⟩ := uncontestedReads G.counts G.domain G.knows G.finite G.chain G.law
  -- no root is against it, as long as no lock is
  have against : ∀ {w}, G.Through m e s₀ w C → ∀ v t, slotAt t + 1 ≤ w → OneChain C (Φ v t).root := fun {w} Th v t hw => by
    have hl : (Φ v t).root ≤ (Φ v (4 * (slotAt t + 1) + 2)).root := h.climbs v t _ (by unfold slotAt; omega)
    rcases G.law.root v (slotAt t + 1) with h0 | ⟨u, i, hi, X, hX, h3⟩
    · exact Or.inr ((hl.trans h0.le).trans bot_le)
    · exact one_down ht (Th.fit i (by omega) u X hX) le_rfl (hl.trans h3)
  constructor
  · -- after the first good slot
    intro v t h5 h6 h7
    change e < slotAt t at h5
    obtain ⟨p, ep⟩ : ∃ p, slotAt t = p + 1 := ⟨slotAt t - 1, by omega⟩
    have good : ∀ i, e ≤ i → i ≤ slotAt t → (q.outcome (wide k c committee rank Φ dom q) r).good i := h6
    have Th := thr (slotAt t + 1) fun i a b => good i a (by omega)
    have hv : v ∈ r.awake p := by have := h7.2 (by omega); rwa [show slotAt t - 1 = p by omega] at this
    have one := against Th v t le_rfl
    have T : Turn k c committee rank Φ dom q r (slotAt t) := ⟨G, Nat.zero_le _, (good _ h5.le le_rfl).1, (good _ h5.le le_rfl).2⟩
    have hA : ∀ i, s₀ < i → i ≤ slotAt t + 1 → (r.outcome (wide k c committee rank Φ dom q)).AllVoteFor i C := fun i a b => all i a fun j c d => good j c (by omega)
    have quick : ∀ {w : Write V B}, w ∈ q.all v (slotAt t + 1) → OneChain C w.block := fun {w} hw =>
      let ⟨x, hx, h3⟩ := (G.sound (slotAt t + 1)).voted v w hw
      ht _ _ _ (hA _ (by omega) le_rfl x hx) h3
    have hgp := (good p (by omega) (by omega)).1
    have hu : r.Uncontested (wide k c committee rank Φ dom q) (p + 1) C := Th.uncontested (by omega)
    have conf : r.Confirms (wide k c committee rank Φ dom q) v p C := by
      refine ⟨in_output h G.counted qr hgp.toOnTime (hA p (by omega) (by omega)) (hq ▸ hu) (Chain.root_one h qr hu v) hv, fun X hX => ?_⟩
      rcases vetoes_from hX with ⟨Y, hY, h3⟩ | ⟨E, hE, h3⟩
      · exact one_down ht (Th.fit p (by omega) v Y hY) le_rfl h3
      · obtain ⟨x, hx, h4⟩ := (G.sound (p + 1)).voted v E hE
        exact ht _ _ _ (hA (p + 1) (by omega) (by omega) x hx) (h3.trans h4)
    have t1 : 4 * slotAt t + 2 ≤ t ∧ t ≤ 4 * slotAt t + 5 := by unfold slotAt at h5 ⊢; omega
    refine ⟨?_, T.head_ge rfl one (fun hr => ?_) (fun X hX => ?_) (fun hr => Or.inl (T.look_all (hA _ (by omega) (by omega)) h7.1 (by omega) (by omega) t1.1 hr)) (D.heads v t h7)⟩
    · rcases count_rec G N conf with h3 | h3
      · exact (h3.trans (h.climbs v _ _ (by omega))).trans (root_le_orRoot _ _ _)
      · exact kept_of G N one (by rw [ep]; exact h3) fun _ w hw => quick (List.mem_append_left _ hw)
    · have there := T.there (Or.inl (hA _ (by omega) (by omega))) (h.before _ 2 _ (by omega) h7.1) ((h.climbs v _ _ t1.1).trans hr)
      have := G.law.stays v (slotAt t + 1) t (by omega) (4 * slotAt t + 2) t1.1 C (Or.inl there) (Th.uncontested le_rfl) Set.univ (fun _ _ _ _ => trivial) trivial fun _ _ _ _ _ _ => trivial
      rwa [inside_univ] at this
    · rcases live_from hX with ⟨i, hi, Y, hY, h3⟩ | ⟨-, E, hE, h3⟩ | ⟨p', e', R, hR, h3⟩
      · exact one_down ht (Th.fit i (by omega) v Y hY) le_rfl h3
      · exact one_down ht (quick (List.mem_append_left _ hE)) le_rfl h3
      · obtain rfl : p' = p := by omega
        exact ht _ _ _ (result_has h G.counted qr hgp.toOnTime (hA p' (by omega) (by omega)) hu hR) h3
  · -- during the outage
    intro v ha t h5 h6 h7 E hE
    change m < slotAt t at h5
    change slotAt t ≤ e at h6
    have h7 : slotAt (t + 1) + 1 ≤ e + 1 := h7
    have Th := thr (e + 1) fun i a b => by omega
    have part : ∀ {Y}, OneChain C Y → E ≤ Y → OneChain C E := fun h3 h4 => one_down ht h3 le_rfl h4
    have hE := hE.1
    rcases orRoot_cases (r.has v t) (Φ v t).root ((q.display r (goldilocks k c committee rank Φ dom q) head).record v t) with ⟨-, e1⟩ | ⟨-, e1⟩
    swap
    · exact part (against Th v t (by omega)) (hE.trans (le_of_eq e1))
    have hE := hE.trans (le_of_eq e1)
    have early : ∀ {i} {w : Write V B}, i ≤ e → w ∈ q.all v i → OneChain C w.block := fun hi hw => Th.quick (by omega) ⟨v, _, hw, le_rfl⟩
    have base : (q.display r (goldilocks k c committee rank Φ dom q) head).record v t = (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (slotAt t) → OneChain C E := fun e2 => by
      rw [e2] at hE
      rcases rec_from G N v (slotAt t) with h3 | ⟨i, hi, h3⟩ | ⟨i, hi, w, hw, h3⟩
      · exact Or.inr ((hE.trans h3.le).trans bot_le)
      · refine part ?_ hE
        rcases Nat.lt_or_ge i m with h4 | h4
        · exact D.kn_one (settled s₀ (by omega)) (settled i h4) (Or.inl hC) (Or.inl ((D.round i (settled i h4)).confirmed h3))
        · obtain ⟨⟨R, hR, hRR⟩, hv⟩ := h3
          rcases armed v ha i h4 (by omega) with low | ⟨X, hX, hCX⟩
          · exact ht _ _ R ((low.trans (h.climbs v _ _ (by omega))).trans (output_root qr hR)) hRR
          · exact (hv X hX).elim (fun h1 => ht _ _ X hCX h1) fun h1 => Or.inl (hCX.trans h1)
      · exact part (early (by omega) hw) (hE.trans h3.le)
    by_cases h8 : t = 4 * slotAt t + 5
    · have e' : (q.display r (goldilocks k c committee rank Φ dom q) head).record v t = q.renews r v (slotAt t + 1) 1 ((fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (slotAt t)) := (disp_record v t).trans (ite_eq_left h8)
      rcases renews_from (has := r.has v (4 * (slotAt t + 1) + 2)) (ws := q v (slotAt t + 1) 1) (E := (fun v s => r.record (goldilocks k c committee rank Φ dom q) v s (q.renews r)) v (slotAt t)) with h3 | ⟨w, hw, h3⟩
      · exact base (e'.trans h3)
      · exact part (early (i := slotAt t + 1) (by unfold slotAt at *; omega) (List.mem_append_left _ hw)) (hE.trans (e'.trans h3).le)
    · exact base ((disp_record v t).trans (ite_eq_right h8))

/-! ## There is always a head -/

omit [Finite V] in
theorem live_sub {v t X} (hX : X ∈ liveAt k c committee Φ q r (goldilocks k c committee rank Φ dom q) v t) : (t = 4 * slotAt t + 5 ∧ X ∈ r.locks (wide k c committee rank Φ dom q) v (slotAt t + 1)) ∨ (t = 4 * slotAt t + 4 ∧ ∃ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v (slotAt t)).all, X = L.block) ∨
    t < 4 * slotAt t + 4 ∧ ∃ m, slotAt t = m + 1 ∧ ∃ L ∈ ((q.counted (Today.locks count committee k c) Φ (Fresh.fast k c) twoProposals r) v m ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v m)).all, X = L.block ∧ m + 1 ≤ L.last := by
  rcases hs : slotAt t with _ | s
  · unfold liveAt at hX
    dsimp only [Set.mem_ofPred_eq] at hX
    rw [hs] at hX
    exact Or.inl ⟨by omega, hX.2⟩
  · unfold liveAt at hX
    dsimp only [Set.mem_ofPred_eq] at hX
    rw [hs] at hX
    dsimp only at hX
    split at hX
    · exact Or.inl ⟨by omega, hX⟩
    split at hX
    · obtain ⟨L, ⟨hL, hl⟩, rfl⟩ := hX
      exact Or.inr (Or.inr ⟨by omega, s, rfl, L, hL, rfl, hl⟩)
    · obtain ⟨L, hL, rfl⟩ := hX
      exact Or.inr (Or.inl ⟨by unfold slotAt at hs; omega, L, hL, rfl⟩)

theorem live_one (G : Given k c committee rank Φ dom q r) (v : V) (t : Nat) : ∀ X ∈ liveAt k c committee Φ q r (goldilocks k c committee rank Φ dom q) v t, ∀ Y ∈ liveAt k c committee Φ q r (goldilocks k c committee rank Φ dom q) v t, OneChain X Y := by
  have ht := G.chain.tree
  intro X hX Y hY
  rcases live_sub hX with ⟨e, hX⟩ | ⟨e, L, hL, rfl⟩ | ⟨e, m, em, L, hL, rfl, hl⟩ <;> rcases live_sub hY with ⟨e', hY⟩ | ⟨e', M, hM, rfl⟩ | ⟨e', m', em', M, hM, rfl, hl'⟩ <;> try omega
  · exact G.binds_one v _ _ X hX Y hY
  · exact G.stock_one v _ L hL M hM
  obtain rfl : m = m' := by omega
  have h1 : One (atCount k c committee Φ q r v m) := (G.after_one (G.stock_one v m)).writes ht (G.rule.may v m).2
  have h2 : One (kept k c committee Φ q r v m) := by
    unfold kept
    split
    · exact h1
    · exact h1.down ht stored_below
  have cases' : ∀ L ∈ ((q.counted (Today.locks count committee k c) Φ (Fresh.fast k c) twoProposals r) v m ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) q twoProposals r) v m)).all, m + 1 ≤ L.last → L ∈ (kept k c committee Φ q r v m).all ∨ ∃ R N, r.result v m = some R ∧ L.block ≤ N ∧ N ≤ R ∧ ∀ M ∈ (kept k c committee Φ q r v m).all, OneChain N M.block := by
    rintro L ((((hL | hL) | hL) | hL) | hL) hl
    · exact Or.inl (Or.inl (Or.inl hL))
    · exact Or.inl (Or.inl (Or.inr hL))
    · obtain ⟨_, ⟨⟨N, hN, rfl⟩, -⟩, h3, h4⟩ := put_from hL
      obtain ⟨R, hR, h5⟩ := written_result hN (hl.trans h4.le)
      exact Or.inr ⟨R, _, hR, h3, (highestUpTo_le _ _).trans h5, highestUpTo_stays (stays := fun X => ∀ M ∈ (kept k c committee Φ q r v m).all, OneChain X M.block) (fun _ _ => Or.inl bot_le) N.block⟩
    · exact Or.inl (Or.inr hL)
    · exact hL.elim
  rcases cases' L hL hl with hL | ⟨R, N, hR, a, a', a''⟩ <;> rcases cases' M hM hl' with hM | ⟨R', N', hR', b, b', b''⟩
  · exact h2 L hL M hM
  · exact (one_down ht (b'' L hL) b le_rfl).symm
  · exact one_down ht (a'' M hM) a le_rfl
  · obtain rfl := Option.some.inj (hR.symm.trans hR')
    exact ht _ _ _ (a.trans a') (b.trans b')

theorem live_finite (G : Given k c committee rank Φ dom q r) (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) (v : V) (t : Nat) : (liveAt k c committee Φ q r (goldilocks k c committee rank Φ dom q) v t).Finite := by
  have h1 : ∀ j, {X | Fixed q r j X}.Finite := fun j => by
    have h2 : {X | r.Found j X}.Finite := by
      refine (Set.finite_iUnion (f := fun u : V => {X | ∃ R, r.result u j = some R ∧ X ≤ R}) fun u => ?_).subset fun X ⟨u, hu⟩ => Set.mem_iUnion.2 ⟨u, hu⟩
      rcases r.result u j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    refine (h2.union (Set.finite_iUnion fun u : V => G.knows.finite u (4 * j + 2))).subset fun X hX => hX.imp id fun hX => ?_
    obtain ⟨n, rfl⟩ := G.start hX
    obtain ⟨u, w, hw, h⟩ := hX
    obtain ⟨x, hx, h3⟩ := write_vote G hw
    exact Set.mem_iUnion.2 ⟨u, G.knows.below u _ _ (G.blocks u n w hw _ hx) X (h.trans h3)⟩
  refine ((Set.finite_Iio (slotAt t + 2)).biUnion fun j _ => h1 j).subset fun X hX => ?_
  have put : ∀ j < slotAt t + 2, Fixed q r j X → X ∈ ⋃ j ∈ Set.Iio (slotAt t + 2), {X | Fixed q r j X} := fun j hj h => Set.mem_biUnion (Set.mem_Iio.2 hj) h
  rcases live_from hX with ⟨i, hi, Y, hY, h⟩ | ⟨-, E, hE, h⟩ | ⟨m, e, R, hR, h⟩
  · rcases holds_fixed hY with ⟨j, hj, ⟨u, R, h2, h3⟩ | ⟨u, w, h2, h3⟩⟩ | ⟨u, w, h2, h3⟩
    · exact put j (by omega) (Or.inl ⟨u, R, h2, h.trans h3⟩)
    · exact put j (by omega) (Or.inr ⟨u, w, h2, h.trans h3⟩)
    · exact put i (by omega) (Or.inr ⟨u, w, h2, h.trans h3⟩)
  · exact put _ (Nat.lt_succ_self _) (Or.inr (quickly_of (Or.inl rfl) hE h))
  · exact put m (by omega) (Or.inl ⟨v, R, hR, h⟩)
end

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}

/-- **There is a head at every time.** -/
theorem outputThere : OutputThere V B k c := by
  intro committee rank r f justified K honest q Φ P hr few fin off v t
  have G : Given k c committee rank (lim f K) r.domain q r := given hr few
  obtain ⟨H, hH⟩ := (framedHeads V B count rank (Φ v t) Set.univ (highestUpTo (Φ v t).Fits '' liveAt k c committee Φ q r P v t) (slotAt t) (r.look v (slotAt t) (t - 4 * slotAt t) t) hr.ranks (G.finite v t)
    (rootInReach V B f justified K _ r honest hr.finality hr.tied off v t) (fun W hW => hW.2.1) (by
      rintro _ ⟨X, -, rfl⟩
      exact highestUpTo_stays (stays := (Φ v t).Fits) (Or.inr bot_le) X)).1 ((live_finite G fin v t).image _) (by
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
      exact one_down G.chain.tree (live_one G v t X hX Y hY) (highestUpTo_le _ _) (highestUpTo_le _ _))
  refine ⟨H, H, ?_, Or.inl rfl⟩
  change (let L := forHead Φ (fun _ _ => Set.univ) v (slotAt t) t; (byScore _ rank L.cross L.stop _ _).IsEnd (insert L.root _) H)
  rw [Today.forHead_univ]
  rw [inside_univ] at hH
  exact hH

/-- **The claims about the output hold.** -/
theorem outputClaims : OutputClaims V B k c := by
  intro committee rank r f justified K honest q head Φ P o d hr few hh
  have G : Given k c committee rank (lim f K) r.domain q r := given hr few
  have D : Shown k c committee rank (lim f K) r.domain q r head k 0 0 := shown_start G (notes hr.ruled G) hh
  exact ⟨⟨D.safe le_rfl fun u t C _ _ h3 h4 => D.src_of h3 h4.1 fun _ j hj _ => ⟨fun i a b => h3.1 i a (by omega), Nat.zero_le j, Or.inl rfl⟩, D.hasAll, D.live', fun _ => D.survives⟩,
    fun v s C hs hC t h1 h2 h3 => D.atOnce hs (Nat.zero_le s) hC h1 h2 h3⟩
end

end Consensus.Layers.Optimistic
end
