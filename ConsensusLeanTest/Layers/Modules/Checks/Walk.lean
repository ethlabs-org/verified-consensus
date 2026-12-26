module
public import ConsensusLeanTest.Layers.Modules.Feature.WalkGlue
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Preorder.Finite

public section

/-! # Throwaway proofs of obligations: the walk

They show that the obligations hold as stated. Not tidied, and not part of the design. -/

set_option linter.all false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Consensus.Layers.Modules
variable {V B : Type} [PartialOrder B]

theorem o_passes : Walk.Passes := by
  intro V B _ rank size hm tree fin votes X C hle hC
  -- induction on the number of blocks between X and C
  induction hn : ({Y | X < Y ∧ Y ≤ C}).ncard using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  rcases hle.eq_or_lt with rfl | hlt
  · exact .refl
  have finU : ({Y | X < Y ∧ Y ≤ C}).Finite := (fin C).subset fun _ h => h.2
  obtain ⟨Z, hZ⟩ := finU.exists_minimal ⟨C, hlt, le_rfl⟩
  have cov : X ⋖ Z := ⟨hZ.1.1, fun W h1 h2 => h2.not_ge (hZ.2 ⟨h1, h2.le.trans hZ.1.2⟩ h2.le)⟩
  have mZ : Majority size votes votes Z := hC.mono hm hZ.1.2
  have sZ : size (support votes votes Z) ≤ score size votes Z := hm.mono _ _ Set.subset_union_right
  have step : Step rank size votes X Z := by
    refine ⟨cov, by unfold Majority at mZ; omega, fun W hW hne => Or.inl ?_⟩
    have conf : ¬ OneChain Z W := by
      rintro (h | h)
      · exact hW.2 cov.1 (lt_of_le_of_ne h (Ne.symm hne))
      · exact cov.2 hW.1 (lt_of_le_of_ne h hne)
    have disj : support votes votes Z ∩ (doubles votes ∪ support votes votes W) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨⟨⟨Y, hY, hZY⟩, hu⟩, ⟨P, Q, hP, hQ, hPQ⟩ | ⟨⟨Y', hY', hWY⟩, -⟩⟩
      · exact hPQ (hu P Q hP hQ)
      · exact conf (tree _ _ Y hZY (hu Y Y' hY hY' ▸ hWY))
    have sub : support votes votes Z ∪ (doubles votes ∪ support votes votes W) ⊆ heard votes := by
      rintro x (⟨⟨Y, hY, -⟩, -⟩ | ⟨P, Q, hP, -⟩ | ⟨⟨Y, hY, -⟩, -⟩)
      · exact ⟨Y, hY⟩
      · exact ⟨P, hP⟩
      · exact ⟨Y, hY⟩
    have h1 := hm.add (support votes votes Z) (doubles votes ∪ support votes votes W)
    have h2 := hm.mono _ _ sub
    rw [disj, hm.empty] at h1
    unfold Majority at mZ
    change size (doubles votes ∪ support votes votes W) < _
    omega
  refine .head step (ih _ ?_ Z hZ.1.2 rfl)
  rw [← hn]
  exact Set.ncard_lt_ncard ⟨fun Y h => ⟨cov.1.trans h.1, h.2⟩, fun h => (h ⟨cov.1, hZ.1.2⟩).1.ne rfl⟩ finU

theorem o_walkHead : Walk.HeadExists := by
  classical
  intro V B _ _ _ rank size ρ l hm hb hsh hf tree fin r hw v s votes few
  have back := fun i s M (hM : M ∈ r.locks v i s) => hb r v i s M (hw v i ▸ hM)
  have shr : ∀ i s s', s' ≤ s → r.locks v i s ⊆ r.locks v i s' := fun i s s' h => by rw [hw]; exact hsh r v i s s' h
  have hlock : ∀ X Y, r.Locked v (s+1) X → r.Locked v (s+1) Y → OneChain X Y := by
    rintro X Y ⟨i, h1, hL⟩ ⟨j, h3, hM⟩
    rcases le_total i j with h | h
    · exact (hf r v tree back shr j _ h3 Y (hw v j ▸ hM) i h X hL).symm
    · exact hf r v tree back shr i _ h1 X (hw v i ▸ hL) j h Y hM
  let S : Set B := {⊥} ∪ {X | r.Locked v (s+1) X}
  have hS : S.Finite := by
    refine (Set.finite_singleton _).union ?_
    refine ((Set.finite_Iio s).biUnion (t := fun j => {X | ∃ R, r.result v j = some R ∧ X ≤ R}) fun j _ => ?_).subset ?_
    · rcases r.result v j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    · rintro X ⟨j, h1, hL⟩
      exact Set.mem_biUnion (Set.mem_Iio.2 (by omega : j < s)) (back j _ X hL).2
  obtain ⟨X, hX⟩ := hS.exists_maximal ⟨⊥, Or.inl rfl⟩
  have top : ∀ Y, r.Locked v (s+1) Y → Y ≤ X := fun Y hY =>
    (hX.1.elim (fun h => h ▸ Or.inr bot_le) (hlock Y X hY) : OneChain Y X).elim id fun h => hX.2 (Or.inr hY) h
  -- blocks that a step can reach are finitely many
  let U : Set B := {Y | ∃ x, x ∈ support votes votes Y}
  have hU : U.Finite := by
    refine (Set.finite_iUnion (f := fun v : V => {C | v ∈ support votes votes C}) fun v => ?_).subset fun C ⟨x, hx⟩ => Set.mem_iUnion.2 ⟨x, hx⟩
    by_cases hv : ∃ X, (v, X) ∈ votes
    · obtain ⟨X, hX⟩ := hv
      exact (fin X).subset fun C ⟨⟨Y, hY, hCY⟩, hone⟩ => hone Y X hY hX ▸ hCY
    · exact Set.finite_empty.subset fun C ⟨⟨X, hX, _⟩, _⟩ => hv ⟨X, hX⟩
  have inU : ∀ {Y Z}, Step rank (size s) votes Y Z → Z ∈ U := by
    intro Y Z h
    by_contra hn
    have h0 : support votes votes Z = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => hn ⟨x, hx⟩
    have h1 := h.2.1
    unfold score at h1
    rw [h0, Set.union_empty] at h1
    omega
  have finR : {Y | Relation.ReflTransGen (Step rank (size s) votes) X Y}.Finite :=
    ((Set.finite_singleton X).union hU).subset fun Y hY => by
      rcases Relation.ReflTransGen.cases_tail hY with h | ⟨Z, -, h⟩
      · exact Or.inl h
      · exact Or.inr (inU h)
  obtain ⟨H, hH⟩ := finR.exists_maximal ⟨X, Relation.ReflTransGen.refl⟩
  exact ⟨H, X, hX.1, top, hH.1, fun Y hY => hY.1.1.not_ge (hH.2 (hH.1.tail hY) hY.1.le)⟩

/-- Two blocks that are not on one chain can both have a majority for the head. -/
theorem two_majorities : ∃ votes : Votes (Fin 3) Bool, ∀ b, (heard votes).ncard < 2 * score Set.ncard votes b := by
  refine ⟨{(0, true), (0, false), (1, true), (2, false)}, fun b => ?_⟩
  have h : (heard ({(0, true), (0, false), (1, true), (2, false)} : Votes (Fin 3) Bool)).ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
  have two : ∀ x : Fin 3, x ≠ 0 → ({0, x} : Set (Fin 3)).ncard = 2 := fun x hx => Set.ncard_pair hx.symm
  have : 2 ≤ score Set.ncard ({(0, true), (0, false), (1, true), (2, false)} : Votes (Fin 3) Bool) b := by
    cases b
    · refine (two 2 (by decide)).ge.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
      rintro x (rfl | rfl)
      · exact Or.inl ⟨true, false, by simp, by simp, by simp⟩
      · refine Or.inr ⟨⟨false, by simp, le_rfl⟩, fun X Y hX hY => ?_⟩
        simp at hX hY; simp_all
    · refine (two 1 (by decide)).ge.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
      rintro x (rfl | rfl)
      · exact Or.inl ⟨true, false, by simp, by simp, by simp⟩
      · refine Or.inr ⟨⟨true, by simp, le_rfl⟩, fun X Y hX hY => ?_⟩
        simp at hX hY; simp_all
  omega
end Consensus.Layers.Modules
end
