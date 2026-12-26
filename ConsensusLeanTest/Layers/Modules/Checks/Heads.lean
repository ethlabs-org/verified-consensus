module
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksCodeObligations
public import ConsensusLeanTest.Layers.Modules.Chain.Obligations
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite

public section

/-! # Throwaway proofs of obligations: heads, and the code of slow locks

They show that the obligations hold as stated. Not tidied, and not part of the design. -/

set_option linter.all false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Consensus.Layers.Modules

theorem o_head : Chain.HeadExists := by
  classical
  intro V B _ _ _ D l hm hb hsh hf tree fin r hw v s votes
  have back := fun i s M (hM : M ∈ r.locks v i s) => hb r v i s M (hw v i ▸ hM)
  have shr : ∀ i s s', s' ≤ s → r.locks v i s ⊆ r.locks v i s' := fun i s s' h => by rw [hw]; exact hsh r v i s s' h
  have hlock : ∀ X Y, r.Locked v (s+1) X → r.Locked v (s+1) Y → OneChain X Y := by
    rintro X Y ⟨i, h1, hL⟩ ⟨j, h3, hM⟩
    rcases le_total i j with h | h
    · exact (hf r v tree back shr j _ h3 Y (hw v j ▸ hM) i h X hL).symm
    · exact hf r v tree back shr i _ h1 X (hw v i ▸ hL) j h Y hM
  have maj : ∀ C E, Majority (D.size s) votes votes C → Majority (D.size s) votes votes E → OneChain C E := by
    intro C E hC hE
    have sub : ∀ C : B, support votes votes C ⊆ heard votes := fun _ _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, hX⟩
    obtain ⟨v, ⟨⟨X, hX, hCX⟩, hv⟩, ⟨Y, hY, hDY⟩, -⟩ : (support votes votes C ∩ support votes votes E).Nonempty := by
      by_contra hn
      have h1 := (hm s).add (support votes votes C) (support votes votes E)
      have h2 := (hm s).mono _ _ (Set.union_subset (sub C) (sub E))
      rw [Set.not_nonempty_iff_eq_empty.1 hn, (hm s).empty] at h1
      unfold Majority at hC hE
      omega
    exact tree _ _ X hCX (hv X Y hX hY ▸ hDY)
  have finMaj : {C | Majority (D.size s) votes votes C}.Finite := by
    refine (Set.finite_iUnion (f := fun v : V => {C | v ∈ support votes votes C}) fun v => ?_).subset fun C hC => ?_
    · by_cases hv : ∃ X, (v, X) ∈ votes
      · obtain ⟨X, hX⟩ := hv
        exact (fin X).subset fun C ⟨⟨Y, hY, hCY⟩, hone⟩ => hone Y X hY hX ▸ hCY
      · exact Set.finite_empty.subset fun C ⟨⟨X, hX, _⟩, _⟩ => hv ⟨X, hX⟩
    · obtain ⟨v, hv⟩ : (support votes votes C).Nonempty := by
        by_contra hn
        have hC : Majority (D.size s) votes votes C := hC
        rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, (hm s).empty] at hC
        omega
      exact Set.mem_iUnion.2 ⟨v, hv⟩
  let S : Set B := {⊥} ∪ {X | r.Locked v (s+1) X} ∪ {C | Majority (D.size s) votes votes C ∧ ∀ X, r.Locked v (s+1) X → OneChain C X}
  have hS : S.Finite := by
    refine ((Set.finite_singleton _).union ?_).union (finMaj.subset fun C hC => hC.1)
    refine ((Set.finite_Iio s).biUnion (t := fun j => {X | ∃ R, r.result v j = some R ∧ X ≤ R}) fun j _ => ?_).subset ?_
    · rcases r.result v j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    · rintro X ⟨j, h1, hL⟩
      exact Set.mem_biUnion (Set.mem_Iio.2 (by omega : j < s)) (back j _ X hL).2
  obtain ⟨H, hH⟩ := hS.exists_maximal ⟨⊥, Or.inl (Or.inl rfl)⟩
  have top : ∀ X ∈ S, OneChain X H → X ≤ H := fun X hX h => h.elim id fun h => hH.2 hX h
  refine ⟨H, fun X hX => top X (Or.inl (Or.inr hX)) ?_, fun C hC hl => top C (Or.inr ⟨hC, hl⟩) ?_, ?_⟩
  · rcases hH.1 with (rfl | h) | h
    · exact Or.inr bot_le
    · exact hlock X H hX h
    · exact (h.2 X hX).symm
  · rcases hH.1 with (rfl | h) | h
    · exact Or.inr bot_le
    · exact hl H h
    · exact maj C H hC h.1
  · exact hH.1.elim (fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h.1)

theorem o_coded : Slow.Coded := by
  intro V B _ _ k hk tree fin
  refine ⟨rfl, fun q v j => funext fun s => ?_⟩
  have recs : ∀ X, q.Rests k v j X ↔ k ≤ j + 1 ∧ ∀ i, j < i + k → i ≤ j → ∃ R, (Slow.code k : Node.Code V B).recent (q.result v) j i = some R ∧ X ≤ R := by
    intro X
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun h1 => forall_congr' fun h2 => ?_
    simp [Node.Code.recent, Slow.code, h1, h2]
  ext L
  constructor
  · rintro ⟨hL, hlast⟩
    let p : B → Prop := fun X => ∀ i, j < i + k → i ≤ j → ∃ R, (Slow.code k : Node.Code V B).recent (q.result v) j i = some R ∧ X ≤ R
    have hp : p L := ((recs _).1 hL).2
    obtain ⟨R, hR, hLR⟩ := hp j (by omega) le_rfl
    have below : ∀ X, p X → X ≤ R := fun X hX => by
      obtain ⟨R', h1, h2⟩ := hX j (by omega) le_rfl
      exact Option.some.inj (h1.symm.trans hR) ▸ h2
    obtain ⟨Y, hY⟩ := ((fin R).subset below : {X | p X}.Finite).exists_maximal ⟨_, hp⟩
    have ex : ∃ X, p X ∧ ∀ Y, p Y → Y ≤ X := ⟨Y, hY.1, fun X hX =>
      (tree X Y R (below X hX) (below Y hY.1)).elim id fun h => hY.2 hX h⟩
    refine ⟨⟨ex.choose, ?_, ex.choose_spec.2 _ hp⟩, hlast⟩
    change Slow.lock k _ j = _
    unfold Slow.lock Node.highest
    rw [if_pos hL.1]
    exact dif_pos ex
  · rintro ⟨⟨Y, hY, hLY⟩, hlast⟩
    change Slow.lock k _ j = _ at hY
    unfold Slow.lock at hY
    split at hY
    · next hkj =>
      unfold Node.highest at hY
      split at hY
      · next h =>
        obtain rfl := Option.some.inj hY
        exact ⟨(recs _).2 ⟨hkj, fun i h1 h2 => let ⟨R, h3, h4⟩ := h.choose_spec.1 i h1 h2; ⟨R, h3, hLY.trans h4⟩⟩, hlast⟩
      · cases hY
    · cases hY
end Consensus.Layers.Modules
