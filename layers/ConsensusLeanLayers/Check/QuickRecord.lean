module
public import ConsensusLeanLayers.Check.QuickHeld
public import ConsensusLeanLayers.Optimistic.Output
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas

public section

/-! # Records of nodes that confirm early, and settled slots, for any way to find a head

Not part of the design and not measured.

First come the records of a node. `Rounds` says what the claims about the output need of a run: each
settled slot is a `Round`. This is so from a good start (`rounds_start`) and after a renewal
(`Setting.rounds_renewal`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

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
/-- A part of the record stays, if the new block is not against it, and the root is below one of the two. -/
theorem renew_keeps (hE : E ∈ has) (hC : C ≤ E) (hρ : ρ ≤ C ∨ ρ ≤ R) (hR : OneChain C R) : C ≤ renew has ρ E R := by
  rcases renew_cases (has := has) (ρ := ρ) (E := E) (R := R) with ⟨e, -⟩ | ⟨e, h⟩ <;> rw [e]
  · exact hC
  · exact hR.resolve_right fun h1 => h ⟨h1.trans hC, hE, (hρ.elim id (·.trans h1)).trans hC⟩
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
theorem renews_keeps {has : Set B} {C : B} : ∀ {ws : List (Write V B)} {E : B}, E ∈ has → (∀ w ∈ ws, w.block ∈ has) → C ≤ E → (∀ w ∈ ws, w.limits.root ≤ w.block ∧ OneChain C w.block) → C ≤ renews has ws E
  | [], _, _, _, h, _ => h
  | w :: ws, E, hE, hw, h, h1 => renews_keeps (ws := ws) (E := renew has w.limits.root E w.block) (renew_mem hE (hw w List.mem_cons_self)) (fun w' h' => hw w' (List.mem_cons_of_mem _ h'))
      (renew_keeps hE h (Or.inr (h1 w List.mem_cons_self).1) (h1 w List.mem_cons_self).2) fun w' h' => h1 w' (List.mem_cons_of_mem _ h')
theorem renews_gets {has : Set B} {C : B} {w₀ : Write V B} (hC : C ≤ w₀.block) : ∀ {ws : List (Write V B)} {E : B}, E ∈ has → (∀ w ∈ ws, w.block ∈ has) → w₀ ∈ ws → (∀ w ∈ ws, w.limits.root ≤ w.block ∧ OneChain C w.block) → C ≤ renews has ws E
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
structure Notes (q : Quick V B) (r : Run V B) : Prop where
  genesis : ∀ v t, ⊥ ∈ r.has v t
  blocks : ∀ v s d, d = 1 ∨ d = 2 → ∀ w ∈ q v s d, w.block ∈ r.has v (4 * s + d)

/-- What a node confirms at the count of slot `s`, or early in it. -/
@[expose] def Origin (P : Parts V B) (q : Quick V B) (r : Run V B) (v : V) (s : Nat) (E : B) : Prop :=
  (∃ j < s, r.Confirms P v j E) ∨ ∃ j ≤ s, ∃ w ∈ q.all v j, E = w.block

section
variable {lo : Nat} (G : Given k c committee way Φ dom q r lo) (N : Notes q r) [works : way.Works k c committee Φ dom q r]
include G N

theorem notes_blocks {v s} : ∀ w ∈ q.all v s, w.block ∈ r.has v (4 * s + 2) := fun w hw =>
  (List.mem_append.1 hw).elim (fun h => G.chain.stores v _ _ (by omega) (N.blocks v s 1 (Or.inl rfl) w h)) (N.blocks v s 2 (Or.inr rfl) w)

/-- A result is a block that the node has, above its root. -/
theorem result_in {v s R} (hR : r.result v s = some R) : R ∈ r.has v (4 * s + 2) ∧ (Φ v (4 * s + 6)).root ≤ R := by
  obtain ⟨qr, -⟩ := G.plain_reads
  exact ⟨G.result_known hR le_rfl, qr.aboveRoot v s R hR⟩

/-- The record after a count. -/
theorem rec_cases (v : V) (s : Nat) : r.result v s = Option.none ∧ (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v (s + 1) = q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) ∨
    ∃ R, r.result v s = some R ∧ ((∃ X ∈ ((wider k c committee way Φ dom q)).vetoes r v s, ¬ OneChain R X) ∧ (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v (s + 1) = q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) ∨
      (∀ X ∈ ((wider k c committee way Φ dom q)).vetoes r v s, OneChain R X) ∧ (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v (s + 1) = renew (r.has v (4 * s + 6)) (Φ v (4 * s + 6)).root (q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s)) R) := by
  classical
  have e : (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v (s + 1) = match r.result v s with
    | Option.none => q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s)
    | some R => if (∃ X ∈ ((wider k c committee way Φ dom q)).vetoes r v s, ¬ OneChain R X) ∨ R ≤ q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) ∧ InTree (r.has v (4 * s + 6)) (Φ v (4 * s + 6)).root (q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s)) then q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) else R := rfl
  rw [e]
  rcases hR : r.result v s with _ | R
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨R, rfl, ?_⟩
    by_cases hv : ∃ X ∈ ((wider k c committee way Φ dom q)).vetoes r v s, ¬ OneChain R X
    · exact Or.inl ⟨hv, ite_eq_left (Or.inl hv)⟩
    · refine Or.inr ⟨by push Not at hv; exact hv, ?_⟩
      unfold renew
      by_cases h : R ≤ q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) ∧ InTree (r.has v (4 * s + 6)) (Φ v (4 * s + 6)).root (q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s))
      · exact (ite_eq_left (Or.inr h)).trans (ite_eq_left h).symm
      · exact (ite_eq_right (fun h' => h'.elim hv h)).trans (ite_eq_right h).symm

theorem early_mem {v s} (h : (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s ∈ r.has v (4 * s + 2)) : q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) ∈ r.has v (4 * (s + 1) + 2) :=
  renews_mem (ws := q.all v (s + 1)) (G.chain.stores v _ _ (by omega) h) (notes_blocks G N)
theorem rec_mem (v : V) : ∀ s, (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s ∈ r.has v (4 * s + 2) := by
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
theorem rec_from (v : V) : ∀ s, (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s = ⊥ ∨ Origin (wider k c committee way Φ dom q) q r v s ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) := by
  intro s
  induction s with
  | zero => exact Or.inl rfl
  | succ s ih =>
    have h1 : q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) = ⊥ ∨ Origin (wider k c committee way Φ dom q) q r v (s + 1) (q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s)) := by
      rcases renews_from (has := r.has v (4 * (s + 1) + 2)) (ws := q.all v (s + 1)) (E := (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) with e | ⟨w, hw, e⟩
      · rw [show q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) = (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s from e]
        exact ih.imp id fun h => h.imp (fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩) fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩
      · exact Or.inr (Or.inr ⟨s + 1, le_rfl, w, hw, e⟩)
    rcases rec_cases G N v s with ⟨-, e⟩ | ⟨R, hR, ⟨-, e⟩ | ⟨hv, e⟩⟩ <;> rw [e]
    · exact h1
    · exact h1
    · rcases renew_cases (has := r.has v (4 * s + 6)) (ρ := (Φ v (4 * s + 6)).root) (E := q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s)) (R := R) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact h1
      · exact Or.inr (Or.inl ⟨s, Nat.lt_succ_self s, ⟨R, Or.inl hR, le_rfl⟩, hv⟩)

/-- **Every lock is part of the record**, before the count and after it. -/
theorem rec_step {v s} (ih : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s).all, L.block ≤ (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) : ∀ L ∈ (atCountBy way.ballot way.moved k c committee Φ q r v s).all, L.block ≤ q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) := by
  classical
  have ht := G.chain.tree
  have hE : (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s ∈ r.has v (4 * (s + 1) + 2) := G.chain.stores v _ _ (by omega) (rec_mem G N v s)
  have w1 := fun w (hw : w ∈ q v (s + 1) 1) => notes_blocks G N w (List.mem_append_left _ hw)
  have w2 := fun w (hw : w ∈ q v (s + 1) 2) => notes_blocks G N w (List.mem_append_right _ hw)
  have e : q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s) = renews (r.has v (4 * (s + 1) + 2)) (q v (s + 1) 2) (renews (r.has v (4 * (s + 1) + 2)) (q v (s + 1) 1) ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s)) := List.foldl_append
  rw [e]
  refine writes_below ht (renews_mem hE w1) w2 (G.rule.may v s).2 ?_
  have h1 := writes_below ht hE w1 (G.rule.may v s).1 ih
  change ∀ L ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).all, _
  split
  · exact fun L hL => let ⟨M, hM, h2⟩ := voted_below L hL; h2.trans (h1 M hM)
  · exact h1
theorem rec_below (v : V) : ∀ s, ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s).all, L.block ≤ (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s := by
  classical
  intro s
  induction s with
  | zero => rintro L ((h | h) | h) <;> exact h.elim
  | succ s ih =>
    have h1 := rec_step G N ih
    have ht := G.chain.tree
    set E := q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s)
    -- a lock is one that was kept, or a new one that comes with a result
    have cases' : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v (s + 1)).all, L ∈ (keptBy way.ballot way.moved k c committee Φ q r v s).all ∨ ∃ R, r.result v s = some R ∧ ∃ N ≤ R, L.block ≤ N ∧ ∀ M ∈ (keptBy way.ballot way.moved k c committee Φ q r v s).all, OneChain N M.block := by
      obtain ⟨s1, s2⟩ := stock_succ (k := k) (c := c) (committee := committee) (Φ := Φ) (q := q) (r := r) (v := v) (s := s)
      rintro L ((hL | hL) | hL)
      · obtain ⟨hl, hL | ⟨M, hM, h3, h4⟩⟩ := s1 L hL
        · exact Or.inl (Or.inl hL)
        · obtain ⟨R, hR, h5⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ M hM (by omega)
          exact Or.inr ⟨R, hR, _, (highestUpTo_le _ _).trans h5, h3, highestUpTo_stays (stays := fun X => ∀ M ∈ (keptBy way.ballot way.moved k c committee Φ q r v s).all, OneChain X M.block) (fun _ _ => Or.inl bot_le) M.block⟩
      · exact Or.inl (Or.inr (s2 L hL).2)
      · exact hL.elim
    have kE : ∀ L ∈ (keptBy way.ballot way.moved k c committee Φ q r v s).all, L.block ≤ E := by
      unfold keptBy
      split
      · exact h1
      · exact fun L hL => let ⟨M, hM, h2⟩ := stored_below L hL; h2.trans (h1 M hM)
    intro L hL
    rcases rec_cases G N v s with ⟨h0, e⟩ | ⟨R, hR, h⟩
    · rw [e]
      exact (cases' L hL).elim (kE L) fun ⟨R, hR, _⟩ => absurd (h0.symm.trans hR) (Option.some_ne_none R).symm
    have eK : keptBy way.ballot way.moved k c committee Φ q r v s = (atCountBy way.ballot way.moved k c committee Φ q r v s).stored (Φ v (4 * s + 6)) := by unfold keptBy; rw [ite_eq_right (by rw [hR]; exact Option.some_ne_none R)]
    have hroot := (result_in G N hR).2
    rcases h with ⟨⟨_, ⟨X, hX, rfl⟩, hn⟩, e⟩ | ⟨hv, e⟩ <;> rw [e]
    · rcases cases' L hL with hL | ⟨R', hR', M, h2, h3, h4⟩
      · exact kE L hL
      · obtain rfl := Option.some.inj (hR.symm.trans hR')
        have hX : X ∈ (keptBy way.ballot way.moved k c committee Φ q r v s).all := eK ▸ hX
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
theorem count_rec {v m C} (hC : r.Confirms (wider k c committee way Φ dom q) v m C) : C ≤ (Φ v (4 * m + 6)).root ∨ C ≤ (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v (m + 1) := by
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
theorem rec_next {v s C} (hC : C ≤ q.renews r v (s + 1) 2 ((fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v s)) (hr : (Φ v (4 * s + 6)).root ≤ C) (hR : ∀ R, r.Confirms (wider k c committee way Φ dom q) v s R → OneChain C R) : C ≤ (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v (s + 1) := by
  rcases rec_cases G N v s with ⟨-, e⟩ | ⟨R, hR', ⟨-, e⟩ | ⟨hv, e⟩⟩ <;> rw [e]
  · exact hC
  · exact hC
  · exact renew_keeps (early_mem G N (rec_mem G N v s)) hC (Or.inl hr) (hR R ⟨⟨R, Or.inl hR', le_rfl⟩, hv⟩)
theorem rec_stays {v C n} (hC : C ≤ (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v n) : ∀ n' ≥ n, (n < n' → (Φ v (4 * n' + 2)).root ≤ C) → (∀ m, n ≤ m → m < n' → (∀ R, r.Confirms (wider k c committee way Φ dom q) v m R → OneChain C R) ∧ ∀ w ∈ q.all v (m + 1), OneChain C w.block) → C ≤ (fun v s => r.record (level k c committee way Φ dom q) v s (q.renews r)) v n' := by
  intro n' h
  induction n', h using Nat.le_induction with
  | base => exact fun _ _ => hC
  | succ m hm ih =>
    intro hr one
    have hr := hr (by omega)
    have h1 := ih (fun _ => (G.chain.climbs v _ _ (by omega)).trans hr) fun i h1 h2 => one i h1 (by omega)
    obtain ⟨o1, o2⟩ := one m hm (Nat.lt_succ_self m)
    exact rec_next G N (renews_keeps (ws := q.all v (m + 1)) (G.chain.stores v _ _ (by omega) (rec_mem G N v m)) (notes_blocks G N) h1 fun w hw => ⟨(quick_allowed G.rule w hw).1, o2 w hw⟩) hr o1
end

/-- A lock that is live after the count at which a rule wrote it comes with a result. -/
theorem written_result {v j H} {M : Lock B} (hM : M ∈ (Today.locks count committee k c).writes j (fun i _ => r.notes v i) H) (hl : j + 1 ≤ M.last) : ∃ R, r.result v j = some R ∧ M.block ≤ R := by
  rcases hM with ⟨-, h5, h6⟩ | ⟨-, -, -, h7⟩
  · exact h5.2 j le_rfl (by omega)
  · exact h7.1.1.1

/-! ## Settled slots -/

/-- What is known of a block in slot `n`: it is solid, or somebody confirmed it early in the next slot. -/
@[expose] def Kn (P : Parts V B) (q : Quick V B) (r : Run V B) (n : Nat) (C : B) : Prop := (Carried P q r n C ∨ r.Found n C) ∨ Quickly q (n + 1) C

/-- What the claims need of a run: each settled slot is a round, and what a node holds there is carried, from slot `h` on. -/
structure Rounds (k c : Nat) (committee : Nat → Set V) (way : Way V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) (r : Run V B) (life g h : Nat) (lo : Nat := 0) : Prop where
  given : Given k c committee way Φ dom q r lo
  notes : Notes q r
  round : ∀ s, (q.outcome (wider k c committee way Φ dom q) r).Settled life g s → Round k c committee way Φ dom q r s lo
  /-- The locks of a node that is up when it may propose. -/
  stock : ∀ v s, h ≤ s → (q.outcome (wider k c committee way Φ dom q) r).Settled life g s → v ∈ r.up s 4 → ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s).all, Carried (wider k c committee way Φ dom q) q r s L.block
  /-- What a node that counted slot `m` had before the count, and its result. -/
  counted : ∀ v m, h ≤ m + 1 → (q.outcome (wider k c committee way Φ dom q) r).Settled life g (m + 1) → v ∈ r.awake m → (∀ L ∈ ((Quick.after (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v m ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v m)).older, Carried (wider k c committee way Φ dom q) q r (m + 1) L.block) ∧
    (∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v m).recent, Carried (wider k c committee way Φ dom q) q r (m + 1) L.block) ∧ ∀ R, r.result v m = some R → Carried (wider k c committee way Φ dom q) q r (m + 1) R
  near : h ≤ g + 1
  soon : g = 0 ∨ life ≤ 1

namespace Rounds
variable {life g h lo : Nat} (D : Rounds k c committee way Φ dom q r life g h lo) [works : way.Works k c committee Φ dom q r]
include D

theorem between {n m i : Nat} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hm : (q.outcome (wider k c committee way Φ dom q) r).Settled life g m) (h1 : n ≤ i) (h2 : i ≤ m) : (q.outcome (wider k c committee way Φ dom q) r).Settled life g i := by
  have a := hn.2
  exact ⟨fun j h3 h4 => hm.1 j h3 (by omega), by omega, by omega⟩
theorem solid_all {n m C} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hm : (q.outcome (wider k c committee way Φ dom q) r).Settled life g m) (h : n < m) (hC : Carried (wider k c committee way Φ dom q) q r n C ∨ r.Found n C) : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor m C := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  exact round_later hC i (by omega) fun j h1 h2 => D.round j (D.between hn hm h1 (by omega))
theorem kn_car {n m C} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hm : (q.outcome (wider k c committee way Φ dom q) r).Settled life g m) (h : n < m) (hC : Kn (wider k c committee way Φ dom q) q r n C) : Carried (wider k c committee way Φ dom q) q r m C := by
  rcases hC with hC | hC
  · exact Or.inl (D.solid_all hn hm h hC)
  · rcases (show n + 1 ≤ m from h).lt_or_eq with h' | rfl
    · exact Or.inl (D.solid_all (D.between hn hm (by omega) (by omega)) hm h' (Or.inl (Or.inr hC)))
    · exact Or.inr hC
theorem kn_all {n m C} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hm : (q.outcome (wider k c committee way Φ dom q) r).Settled life g m) (h : n + 1 < m) (hC : Kn (wider k c committee way Φ dom q) q r n C) : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor m C :=
  D.solid_all (D.between hn hm (by omega) h.le) hm h (Or.inl (D.kn_car hn (D.between hn hm (by omega) h.le) (Nat.lt_succ_self n) hC))
theorem solid_one {n X Y} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hX : Carried (wider k c committee way Φ dom q) q r n X ∨ r.Found n X) (hY : Carried (wider k c committee way Φ dom q) q r n Y ∨ r.Found n Y) : OneChain X Y :=
  (D.round n hn).toTurn.solid_one hX hY
/-- Two such blocks are on one chain. -/
theorem kn_one {n m C E} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hm : (q.outcome (wider k c committee way Φ dom q) r).Settled life g m) (hC : Kn (wider k c committee way Φ dom q) q r n C) (hE : Kn (wider k c committee way Φ dom q) q r m E) : OneChain C E := by
  have ht := D.given.chain.tree
  have key : ∀ {n m C E}, (q.outcome (wider k c committee way Φ dom q) r).Settled life g n → (q.outcome (wider k c committee way Φ dom q) r).Settled life g m → n ≤ m → Kn (wider k c committee way Φ dom q) q r n C → Kn (wider k c committee way Φ dom q) q r m E → OneChain C E := by
    intro n m C E hn hm hnm hC hE
    -- a block that is solid now, and one confirmed early in the next slot
    have mix : ∀ {X Y}, Carried (wider k c committee way Φ dom q) q r m X ∨ r.Found m X → Quickly q (m + 1) Y → OneChain X Y := fun hX ⟨v, w, hw, h⟩ =>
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
theorem quiet {n m C v} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (hm : (q.outcome (wider k c committee way Φ dom q) r).Settled life g m) (hC : Kn (wider k c committee way Φ dom q) q r n C) : (∀ R, r.Confirms (wider k c committee way Φ dom q) v m R → OneChain C R) ∧ ∀ w ∈ q.all v (m + 1), OneChain C w.block :=
  ⟨fun _ hR => D.kn_one hn hm hC (Or.inl ((D.round m hm).confirmed hR)), fun w hw => D.kn_one hn hm hC (Or.inr ⟨v, w, hw, le_rfl⟩)⟩
theorem root_kn {v t n} (hn : (q.outcome (wider k c committee way Φ dom q) r).Settled life g n) (ht : t ≤ 4 * (n + 1) + 2) : Kn (wider k c committee way Φ dom q) q r n (Φ v t).root := Or.inl (Or.inl ((D.round n hn).root v t ht))

/-- A slot between the first settled one and a settled one is settled. -/
theorem ok {s j : Nat} (hj : (q.outcome (wider k c committee way Φ dom q) r).Settled life g j) (h1 : g ≤ s) (h2 : s ≤ j) : (q.outcome (wider k c committee way Φ dom q) r).Settled life g s :=
  ⟨fun i a b => hj.1 i a (by omega), h1, by have := D.soon; have := hj.2.2; omega⟩
end Rounds

/-! ## From a good start -/

section
variable [works : way.Works k c committee Φ dom q r]

/-- A slot of a run from a good start is a round. -/
theorem Slot.round {s : Nat} (T : Slot k c committee way Φ dom q r s) : Round k c committee way Φ dom q r s := by
  have T' : Turn k c committee way Φ dom q r s := ⟨T.toGiven, Nat.zero_le s, T.good, T.arrive⟩
  obtain ⟨qr, hq, -⟩ := T'.reading
  have clear : ∀ C, (∀ X, Carried (wider k c committee way Φ dom q) q r s X → OneChain C X) → Clear Φ dom (wider k c committee way Φ dom q) r (s + 1) C := fun C hC => hq ▸ qr.isClear _ _ (T.uncontested hC)
  refine ⟨T', fun v t h => T.root_carried h, clear, fun C hC w hw hW => ((clear C hC).2 w s rfl (T.chain.before s 4 5 (by omega) (T.chain.joined s hw))).2 hw (T.ready (T.chain.joined s hw)) hW,
    fun v t h E hE hall => T.law.free v (s + 1) t h E hE fun u i hi X hX => hall X (T.holds_carried (by omega) hX),
    fun v _ t _ h C hC hall hq => T.late v (s + 1) t (by omega) t le_rfl C hC (T.uncontested hall) hq, fun w hw X hX => ?_, fun w hw X hX => ?_, fun w hw X hX => ?_⟩
  · rcases way_binds_from hX with ⟨Y, hY, h⟩ | ⟨h, -⟩
    · exact T.down h (T.holds_carried le_rfl hY)
    · change 4 * s + 4 = 4 * s + 5 at h; omega
  · rcases way_binds_from hX with ⟨Y, hY, h⟩ | ⟨-, h⟩
    · exact Or.inl (T.down h (T.holds_carried le_rfl hY))
    · exact Or.inr h
  · rcases way_vetoes_from hX with ⟨Y, hY, h⟩ | h
    · exact Or.inl (T.down h (T.holds_carried le_rfl hY))
    · exact Or.inr h

theorem rounds_start (G : Given k c committee way Φ dom q r) (N : Notes q r) : Rounds k c committee way Φ dom q r k 0 0 := by
  have sl : ∀ s, (q.outcome (wider k c committee way Φ dom q) r).Settled k 0 s → Slot k c committee way Φ dom q r s := fun s hs => G.slot fun i h => hs.1 i (by omega) h
  have held : ∀ {v i s} {L : Lock B}, (q.outcome (wider k c committee way Φ dom q) r).Settled k 0 s → i ≤ s → L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v i).all → Carried (wider k c committee way Φ dom q) q r s L.block := fun hs hi hL => (sl _ hs).holds_carried hi (Or.inl ⟨_, hL, rfl⟩)
  refine ⟨G, N, fun s hs => (sl s hs).round, fun v s _ hs _ L hL => held hs le_rfl hL, fun v m _ hs _ => ⟨fun L hL => ?_, fun L hL => held hs (Nat.le_succ m) (Or.inl (Or.inr hL)), fun R hR => Or.inl ((sl _ hs).before m (Nat.lt_succ_self m) R (Or.inl ⟨v, R, hR, le_rfl⟩))⟩, by omega, Or.inl rfl⟩
  obtain ⟨M, hM, h2, -⟩ := after_older L hL
  exact (sl _ hs).down h2 (held hs (Nat.le_succ m) (Or.inl (Or.inl hM)))
end
end

/-! ## What a run gives -/

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {way : Way V B} {dom : V → Nat → Set B}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B}

theorem notes (hr : Ruled k c committee way dom r f justified K honest q) {lo : Nat} (G : Given k c committee way (lim f K) dom q r lo) : Notes q r := by
  refine ⟨hr.tied.genesis, fun v s d hd w hw => ?_⟩
  obtain ⟨M, hM, -, e⟩ := hr.moments v s d hd w hw
  have hw' : w ∈ q.all v s := List.mem_append.2 (hd.imp (by rintro rfl; exact hw) (by rintro rfl; exact hw))
  obtain ⟨n, rfl⟩ := G.start ⟨v, w, hw', le_rfl⟩
  obtain ⟨x, hx, h⟩ := write_vote G hw'
  rw [e] at hx
  exact hM.blocks.2 (hM.below _ hx.2.1 _ h)

/-- **Finality rules out no block that is not against a lock**, whatever a node `v` has learned by the time when it counts slot `s`. -/
@[expose] def Passes (f : Record V B) (justified : B → Option (Nat × B)) (r : Run V B) (v : V) (s : Nat) (C : B) : Prop :=
  ∀ N, Knowing f justified r N v (4 * s + 6) → r.has v (4 * s + 2) ⊆ N.chains → C ∈ N.chains → (N.limits f).Fits C

/-- It is so if no lock is against the block that somebody held in this slot or before, and nothing that somebody confirmed early in the next one. -/
theorem Ruled.passes (hr : Ruled k c committee way dom r f justified K honest q) (tree : Tree B) (stores : ∀ v t t', t ≤ t' → r.has v t ⊆ r.has v t') {v s C} (held : ∀ u, ∀ i ≤ s, ∀ X ∈ (wider k c committee way (lim f K) dom q).holds r u i, OneChain C X)
    (quick : ∀ u, ∀ w ∈ q.all u (s + 1), OneChain C w.block) : Passes f justified r v s C := by
  intro N A _ hC
  have down : ∀ w t (T T' : B), T ≤ T' → q.signs (level k c committee way (lim f K) dom q) r w t T' → q.signs (level k c committee way (lim f K) dom q) r w t T := fun _ _ _ _ => signs_down
  obtain ⟨l0, -⟩ := lawAt hr.finality hr.tied hr.enough down stores
  have signed : ∀ b ∈ N.chains, ∀ p, f.Decided justified (twoThirds V B) b p → p.2 = ⊥ ∨ Old (q.signs (level k c committee way (lim f K) dom q) r) (4 * s + 6) p.2 := fun b hb p => l0 v _ b p (A.sub hb)
  have := fitsKnown hr.finality hr.tied.grows hr.tied.justifies ((hr.tied.knows.finite v _).subset A.sub) A.below (A.root.elim Or.inl fun ⟨b, hb, h, hF⟩ => signed b hb _ (hr.finality.decided hF))
    A.pair signed hC (fun T hT => ?_) (D := Set.univ) trivial fun _ _ _ => trivial
  · rwa [inside_univ] at this
  · rcases (level_old hT).2 (show 4 * s + 6 ≤ 4 * (s + 1) + 2 by omega) with ⟨u, i, hi, X, hX, h1⟩ | ⟨u, w, hw, h1⟩
    · exact (held u i (by omega) X hX).elim (fun h => tree _ _ _ h h1) fun h => Or.inr (h1.trans h)
    · exact (quick u w hw).elim (fun h => tree _ _ _ h h1) fun h => Or.inr (h1.trans h)
end

/-! ## After a renewal -/

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {way : Way V B} {dom : V → Nat → Set B}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B}

namespace Setting
variable (S : Setting k c g H committee way dom r f justified K honest q) [works : way.Works k c committee (lim f K) dom q r]
include S

section
variable {i : Nat} (T : Turn k c committee way (lim f K) dom q r i g) (hF : Fol k c H committee way dom r f K q i) {N : B} (hN : H < f.height N) (cN : Carried (wider k c committee way (lim f K) dom q) q r i N)
include T hF hN cN

/-- At any moment of the slot a node's limits allow each carried block that it knows, if it knows the block of the renewal. -/
theorem fits_known {M : Known B} {v t D} (A : Knowing f justified r M v t) (ht : t ≤ 4 * (i + 1)) (hD : Carried (wider k c committee way (lim f K) dom q) q r i D) (h1 : D ∈ M.chains) (h2 : N ∈ M.chains) : (M.limits f).Fits D := by
  have high : ∀ {C}, H < f.height C → C ∈ M.chains → Carried (wider k c committee way (lim f K) dom q) q r i C → (M.limits f).Fits C := fun hC hk cC => by
    have := S.fits_at T hF A (Or.inl ht) hk hC (fun X hX => T.carried_one cC hX) (D := Set.univ) trivial fun _ _ _ => trivial
    rwa [inside_univ] at this
  by_cases hh : H < f.height D
  · exact high hh h1 hD
  have hle : D ≤ N := (T.carried_one hD cN).resolve_right fun h => by have := S.runs.tied.grows _ _ h; omega
  have hro : OneChain D M.root := (S.root_at T hF A (by omega)).elim (T.carried_one hD) fun h => T.chain.tree _ _ N hle (h.2 N hN)
  rcases high hN h2 cN with ⟨-, W, hW, h3⟩ | h3
  · exact hro.symm.imp (fun h => ⟨h, W, hW, hle.trans h3⟩) id
  · exact Or.inr (hle.trans h3)

/-- **What a node confirmed early in the slot stops the count of the slot before**, if this is against it. -/
theorem early_veto {m v} {w : Write V B} (e : i = m + 1) (hw : w ∈ q.all v (m + 1)) : ∃ X ∈ (wider k c committee way (lim f K) dom q).vetoes r v m, X = w.block := by
  classical
  subst e
  have G := S.given
  have cw : Carried (wider k c committee way (lim f K) dom q) q r (m + 1) w.block := Or.inr ⟨v, w, hw, le_rfl⟩
  -- each write knows both blocks
  have at' : ∀ d, d = 1 ∨ d = 2 → ∀ w' ∈ q v (m + 1) d, ∃ M, Knowing f justified r M v (4 * (m + 1) + d) ∧ w'.limits = M.limits f ∧ w.block ∈ M.chains ∧ N ∈ M.chains := by
    intro d hd w' hw'
    have hw'' : w' ∈ q.all v (m + 1) := List.mem_append.2 (hd.imp (by rintro rfl; exact hw') (by rintro rfl; exact hw'))
    obtain ⟨M, hM, e, e'⟩ := S.runs.moments v (m + 1) d hd w' hw'
    have mem : ∀ {X}, Carried (wider k c committee way (lim f K) dom q) q r (m + 1) X → X ∈ M.chains := fun hX => by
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
  obtain ⟨L, hL, hb⟩ : ∃ L ∈ (atCountBy way.ballot way.moved k c committee (lim f K) q r v m).new, L.block = w.block := by
    refine writes_new_keep ?_ (fw 2 (Or.inr rfl))
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨L, hL, hb⟩ : ∃ L ∈ (q.ready (Fresh.fast k c way.moved) v m (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r v m)).new, L.block = w.block := writes_new_keep (Or.inr ⟨w, h, rfl⟩) (fw 1 (Or.inl rfl))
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

theorem rounds_renewal (gd : ∀ i, g ≤ i → i ≤ a → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) :
    Rounds k c committee way (lim f K) dom q r 1 a (a + 1) g := by
  have G := S.given
  have hja : j ≤ a := hN.time.elim (·.le) fun h => h.1.le
  have hgj := S.age hN.high hN.firm
  have good : ∀ {s}, (q.outcome (wider k c committee way (lim f K) dom q) r).Settled 1 a s → ∀ i, g ≤ i → i ≤ s → (q.outcome (wider k c committee way (lim f K) dom q) r).good i :=
    fun hs i h1 h2 => (Nat.le_total i a).elim (gd i h1) fun h => hs.1 i h h2
  have R : ∀ s, (q.outcome (wider k c committee way (lim f K) dom q) r).Settled 1 a s → Round k c committee way (lim f K) dom q r s g := fun s hs => S.round hN hs.2.1 (good hs)
  refine ⟨G, notes S.runs G, R, fun v s h1 hs hv L hL => S.held_car hN (by omega) (good hs) hv L hL, fun v m h1 hs hvm => ?_, le_rfl, Or.inr le_rfl⟩
  have hm : (q.outcome (wider k c committee way (lim f K) dom q) r).Settled 1 a m := ⟨fun i a b => hs.1 i a (by omega), by omega, by omega⟩
  have Tm := R m hm
  have next : ∀ {Y}, Carried (wider k c committee way (lim f K) dom q) q r m Y ∨ r.Found m Y → Carried (wider k c committee way (lim f K) dom q) q r (m + 1) Y := fun hY => Or.inl (Tm.next hY)
  refine ⟨fun L hL => ?_, fun L hL => ?_, fun R' hR => next (Or.inr ⟨v, R', hR, le_rfl⟩)⟩
  · -- an older lock at the vote before
    have hF' : ∀ i, g ≤ i → i ≤ m → Fol k c H committee way dom r f K q i := fun i _ h => S.fol i fun i' h1 h2 => good hm i' h1 (by omega)
    have hv5 := G.chain.before m 5 6 (by omega) hvm
    have aw : ∀ i, g ≤ i → i ≤ m → v ∈ r.up i 5 ∨ Later H k committee r f q i := fun i h1 h2 => h2.lt_or_eq.elim (S.stayed m (fun i h1 h2 => good hm i h1 h2.le) v (G.chain.before m 4 5 (by omega) hv5) i h1) fun h => Or.inl (h ▸ hv5)
    have one := S.lock_one (by omega) hN.high hN.firm (good hm) hF' aw L hL
    obtain ⟨M, hM, h2, -⟩ := after_older L hL
    obtain ⟨-, i, h3, -, h4⟩ := stock_firm (way := way) hM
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

/-- What the renewal gives in a settled slot. -/
theorem settled_has (gd : ∀ i, g ≤ i → i ≤ a → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) {s} (hs : (q.outcome (wider k c committee way (lim f K) dom q) r).Settled 1 a s) :
    Fol k c H committee way dom r f K q s ∧ Carried (wider k c committee way (lim f K) dom q) q r s N := by
  have hF : Fol k c H committee way dom r f K q s := S.fol s fun i h1 h2 => (Nat.le_total i a).elim (gd i h1) fun h => hs.1 i h h2.le
  have h1 := hs.2.1
  refine ⟨hF, hN.time.elim (fun h => Or.inl (hF j (by omega) N hN.high hN.firm)) fun h => ?_⟩
  rcases h1.lt_or_eq with h2 | h2
  · exact Or.inl (hF j (by omega) N hN.high hN.firm)
  · exact Or.inr (h2 ▸ h.2)

/-- **After the renewal finality rules out nothing that is known** in a settled slot. -/
theorem passes_settled (gd : ∀ i, g ≤ i → i ≤ a → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) {s} (hs : (q.outcome (wider k c committee way (lim f K) dom q) r).Settled 1 a s) {v C} (hv : v ∈ r.up s 2)
    (hC : Kn (wider k c committee way (lim f K) dom q) q r s C) : Passes f justified r v s C := by
  intro M A hsub hk
  have D := S.rounds_renewal hN gd
  have T := (D.round s hs).toTurn
  obtain ⟨hF, cN⟩ := S.settled_has hN gd hs
  have kN : Kn (wider k c committee way (lim f K) dom q) q r s N := Or.inl (Or.inl cN)
  -- what was signed above height `H` is known
  have sig : ∀ {b h Y}, b ∈ M.chains → H < f.height Y → Record.Passed (twoThirds V B) (f.leaving b) (h, Y) → Kn (wider k c committee way (lim f K) dom q) q r s Y := by
    intro b h Y hb hY hq
    have hgs := T.from'
    rcases S.passed_rest (A.sub hb) hq with e | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl (Or.inl (Or.inl fun _ _ => e.le.trans bot_le))
    · rcases Nat.lt_or_ge i s with h3 | h3
      · exact Or.inl (Or.inl (Or.inl (hF i h3 Y hY (Or.inl h1))))
      · obtain rfl : i = s := by omega
        exact Or.inl (Or.inr h1.found)
    · rcases Nat.lt_trichotomy i s with h3 | rfl | h3
      · exact Or.inl (Or.inl (Or.inl (hF i h3 Y hY (Or.inr h1))))
      · exact Or.inl (Or.inl (Or.inr h1))
      · obtain rfl : i = s + 1 := by omega
        exact Or.inr h1
  have high : ∀ {E}, H < f.height E → E ∈ M.chains → Kn (wider k c committee way (lim f K) dom q) q r s E → (M.limits f).Fits E := by
    intro E hE hEk kE
    have hro : OneChain E M.root := (S.root_at T hF A (by omega)).elim (fun h => D.kn_one hs hs kE (Or.inl (Or.inl h))) fun h => Or.inr (h.2 E hE)
    refine hro.symm.imp (fun hr => ?_) id
    have := Today.crosses_if S.runs.finality S.runs.tied.grows S.runs.tied.justifies ((S.runs.tied.knows.finite v _).subset A.sub) A.below A.pair hr hEk (D := Set.univ) trivial
      fun hb hh hq hn => ⟨trivial, (D.kn_one hs hs kE (sig hb (by omega) hq.2.1)).resolve_right hn⟩
    rwa [inside_univ] at this
  by_cases hh : H < f.height C
  · exact high hh hk hC
  have hle : C ≤ N := (D.kn_one hs hs hC kN).resolve_right fun h => by have := S.runs.tied.grows _ _ h; have := hN.high; omega
  have hro : OneChain C M.root := (S.root_at T hF A (by omega)).elim (fun h => D.kn_one hs hs hC (Or.inl (Or.inl h))) fun h => T.chain.tree _ _ N hle (h.2 N hN.high)
  obtain ⟨W, hW, hNW⟩ := S.in_time T hF hv hN.high cN
  rcases high hN.high (A.below W (hsub hW) N hNW) kN with ⟨-, W, hW, h3⟩ | h3
  · exact hro.symm.imp (fun h => ⟨h, W, hW, hle.trans h3⟩) id
  · exact Or.inr (hle.trans h3)

/-- The count before the slot of the renewal confirms nothing against what the node confirmed early in this slot. -/
theorem first_kept (gd : ∀ i, g ≤ i → i ≤ a → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) {v m} {w : Write V B} (e : a = m + 1) (hs : (q.outcome (wider k c committee way (lim f K) dom q) r).Settled 1 a a) (hw : w ∈ q.all v a) {R}
    (hR : r.Confirms (wider k c committee way (lim f K) dom q) v m R) : OneChain w.block R := by
  obtain ⟨hF, cN⟩ := S.settled_has hN gd hs
  obtain ⟨X, hX, rfl⟩ := S.early_veto ((S.rounds_renewal hN gd).round a hs).toTurn hF hN.high cN e (e ▸ hw)
  exact (hR.2 _ hX).symm

end Setting
end

end Consensus.Layers.Optimistic
end
