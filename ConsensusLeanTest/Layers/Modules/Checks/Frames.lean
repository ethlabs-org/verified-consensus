module
public import ConsensusLeanTest.Layers.Modules.Feature.FramesObligations
public import ConsensusLeanTest.Layers.Modules.Chain.ReadingGlue
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Preorder.Finite

public section

/-! # Throwaway proofs of obligations: limits from finality

They show that the obligations hold as stated. Not tidied, and not part of the design. -/

set_option linter.all false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Consensus.Layers.Modules
variable {V B : Type} [PartialOrder B] [OrderBot B]

theorem honest_in {V B : Type} [Finite V] {honest : Set V} {votes : Set (V × Nat × B)} {p : Nat × B}
    (hq : Finality.TwoThirds votes p) (he : 3 * honestᶜ.ncard < 2 * Nat.card V) : ∃ x ∈ honest, (x, p) ∈ votes := by
  by_contra hn
  push Not at hn
  have h1 := Set.ncard_le_ncard (s := {v | (v, p) ∈ votes}) (t := honestᶜ) (fun x hx hh => hn x hh hx) (Set.toFinite _)
  unfold Finality.TwoThirds at hq
  omega

theorem o_fromFinality : Frames.FromFinality := by
  intro V B _ _ _ f K r honest hf h
  have rooted : ∀ v s, K.root v s = ⊥ ∨ ∃ u t, t < s ∧ r.Locked u t (K.root v s) := by
    intro v s
    refine (h.root v s).imp_right fun ⟨b, hb, e, he⟩ => ?_
    obtain ⟨x, hx, hv⟩ := honest_in (hf.finalize b e _ he).2.2.2.1 h.enough
    obtain ⟨t, h1, h2⟩ := h.signed v s b hb e _ x hx hv
    exact ⟨x, t, h1, h2⟩
  refine ⟨rooted, fun v i s C his hC held => ?_⟩
  have hCs : C ∈ K.chains v s := by
    rcases hC with ⟨x, Y, h1, h2⟩ | h1
    · exact h.below v s Y (h.grows v (i + 1) s his (h.votes v i x Y h1)) C h2
    · refine h.below v s (K.root v (i + 1)) (h.grows v (i + 1) s his ?_) C h1
      rcases h.root v (i + 1) with h2 | ⟨b, h2, e, h3⟩
      · rw [h2]; exact h.genesis v _
      · exact h.below v _ b h2 _ (hf.finalize b e _ h3).2.2.1
  have hroot : OneChain C (K.root v s) := (rooted v s).elim (fun h => h ▸ Or.inr bot_le) fun ⟨u, t, h1, h2⟩ => held u t _ h1 h2
  rcases hroot with hr | hr
  · exact Or.inr hr
  left
  refine ⟨hr, ?_⟩
  by_cases hmax : ∀ c' ∈ K.chains v s, f.height c' ≤ f.height C + 1
  · exact ⟨C, hCs, le_rfl, hmax⟩
  push Not at hmax
  obtain ⟨c0, hc0, hh0⟩ := hmax
  obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ f.height (h.finite v s) ⟨_, hCs⟩
  have hh : f.height C + 1 < f.height c := hh0.trans_le (hmax c0 hc0)
  obtain ⟨T, hT, hTh, hq⟩ := h.leave c _ (by omega) hh
  obtain ⟨x, hx, hv⟩ := honest_in hq h.enough
  obtain ⟨t, h1, h2⟩ := h.signed v s c hc _ _ x hx hv
  refine ⟨c, hc, (held x t T h1 h2).elim (fun h => h.trans hT) fun h3 => ?_, fun c' hc' => (hmax c' hc').trans (by omega)⟩
  have := h.heights _ _ h3
  omega

theorem o_framedHead : Frames.HeadExists := by
  classical
  intro V B _ _ _ f K size ρ l r honest hm hb hsh hf hfr h hr fin hoff v s votes
  have tree := hr.tree
  have wr : ∀ i t X, X ∈ r.locks v i t → X ∈ ρ r v i t ∧ ∀ t', i < t' → t' ≤ t → X ∈ (K.frames f).allowed v t' ∨ X ≤ (K.frames f).root v t' :=
    fun i t X hX => (congrFun (hr.writes v i) t).subset hX
  have rw' : ∀ i t X, X ∈ ρ r v i t → (∀ t', i < t' → t' ≤ t → X ∈ (K.frames f).allowed v t' ∨ X ≤ (K.frames f).root v t') → X ∈ r.locks v i t :=
    fun i t X hX h => (congrFun (hr.writes v i) t).superset ⟨hX, h⟩
  have back := fun i t M (hM : M ∈ r.locks v i t) => hb r v i t M (wr i t M hM).1
  have shr : ∀ i t t', t' ≤ t → r.locks v i t ⊆ r.locks v i t' := fun i t t' hh X hX =>
    rw' i t' X (hsh r v i t t' hh (wr i t X hX).1) fun t'' h1 h2 => (wr i t X hX).2 t'' h1 (h2.trans hh)
  have hlock : ∀ X Y, r.Locked v (s+1) X → r.Locked v (s+1) Y → OneChain X Y := by
    rintro X Y ⟨i, h1, hL⟩ ⟨j, h3, hM⟩
    rcases le_total i j with h | h
    · exact (hf r v tree back shr j _ h3 Y (wr j _ Y hM).1 i h X hL).symm
    · exact hf r v tree back shr i _ h1 X (wr i _ X hL).1 j h Y hM
  -- the root is allowed
  have rootOk : K.root v (s + 1) ∈ (K.frames f).allowed v (s + 1) := by
    obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ f.height (h.finite v (s + 1)) ⟨_, h.genesis v _⟩
    refine ⟨le_rfl, ?_⟩
    rcases h.root v (s + 1) with h1 | ⟨b, h1, e, h2⟩
    · exact ⟨c, hc, h1 ▸ bot_le, fun c' hc' => (hmax c' hc').trans (by omega)⟩
    obtain ⟨h3, h4, h5, -, h6⟩ := hfr.finalize b e _ h2
    by_cases hall : ∀ c' ∈ K.chains v (s + 1), f.height c' ≤ f.height b + 1
    · exact ⟨b, h1, h5, hall⟩
    push Not at hall
    obtain ⟨c0, hc0, hh0⟩ := hall
    have := hmax c0 hc0
    obtain ⟨T, hT, -, hq⟩ := h.leave c e h3 (by omega)
    refine ⟨c, hc, ?_, fun c' hc' => (hmax c' hc').trans (by omega)⟩
    by_contra hne
    have hd : K.root v (s + 1) ≠ T := fun e' => hne (e' ▸ hT)
    have h7 := Set.ncard_union_add_ncard_inter {x | (x, e, K.root v (s + 1)) ∈ f.finalizing b} {x | (x, e, T) ∈ f.leaving c}
    have h8 := Set.ncard_le_ncard (s := {x | (x, e, K.root v (s + 1)) ∈ f.finalizing b} ∩ {x | (x, e, T) ∈ f.leaving c}) (t := {v | f.Offends v})
      (fun x hx => ⟨b, c, e, _, T, hd, hx.1, hx.2⟩) (Set.toFinite _)
    have h9 := Set.ncard_le_ncard (Set.subset_univ ({x | (x, e, K.root v (s + 1)) ∈ f.finalizing b} ∪ {x | (x, e, T) ∈ f.leaving c})) (Set.toFinite _)
    rw [Set.ncard_univ] at h9
    unfold Finality.TwoThirds at h6 hq
    omega
  have lockOk : ∀ X, r.Locked v (s+1) X → X ∈ (K.frames f).allowed v (s+1) ∨ X ≤ K.root v (s+1) := fun X ⟨j, h1, hL⟩ =>
    (wr j _ X hL).2 (s+1) (by omega) le_rfl
  have maj : ∀ C E, Majority (size s) votes votes C → Majority (size s) votes votes E → OneChain C E := fun C E hC hE =>
    let ⟨Y, h1, h2⟩ := share (hm s) subset_rfl subset_rfl hC hE; tree _ _ _ h1 h2
  have finMaj : {C | Majority (size s) votes votes C}.Finite := by
    refine (Set.finite_iUnion (f := fun v : V => {C | v ∈ support votes votes C}) fun v => ?_).subset fun C hC => ?_
    · by_cases hv : ∃ X, (v, X) ∈ votes
      · obtain ⟨X, hX⟩ := hv
        exact (fin X).subset fun C ⟨⟨Y, hY, hCY⟩, hone⟩ => hone Y X hY hX ▸ hCY
      · exact Set.finite_empty.subset fun C ⟨⟨X, hX, _⟩, _⟩ => hv ⟨X, hX⟩
    · obtain ⟨v, hv⟩ : (support votes votes C).Nonempty := by
        by_contra hn
        have hC : Majority (size s) votes votes C := hC
        rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, (hm s).empty] at hC
        omega
      exact Set.mem_iUnion.2 ⟨v, hv⟩
  let S : Set B := {K.root v (s+1)} ∪ {X | r.Locked v (s+1) X} ∪ {C | C ∈ (K.frames f).allowed v (s+1) ∧ Majority (size s) votes votes C ∧ ∀ X, r.Locked v (s+1) X → OneChain C X}
  have hS : S.Finite := by
    refine ((Set.finite_singleton _).union ?_).union (finMaj.subset fun C hC => hC.2.1)
    refine ((Set.finite_Iio s).biUnion (t := fun j => {X | ∃ R, r.result v j = some R ∧ X ≤ R}) fun j _ => ?_).subset ?_
    · rcases r.result v j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    · rintro X ⟨j, h1, hL⟩
      exact Set.mem_biUnion (Set.mem_Iio.2 (by omega : j < s)) (back j _ X hL).2
  obtain ⟨H, hH⟩ := hS.exists_maximal ⟨_, Or.inl (Or.inl rfl)⟩
  have top : ∀ X ∈ S, OneChain X H → X ≤ H := fun X hX h => h.elim id fun h => hH.2 hX h
  have rootH : K.root v (s+1) ≤ H := by
    refine top _ (Or.inl (Or.inl rfl)) ?_
    rcases hH.1 with (h | h) | h
    · exact Or.inl h.ge
    · exact (lockOk H h).elim (fun h => Or.inl h.1) Or.inr
    · exact Or.inl h.1.1
  refine ⟨H, ?_, rootH, fun X hX => top X (Or.inl (Or.inr hX)) ?_, fun C ha hr' hC hl => top C (Or.inr ⟨ha, hC, hl⟩) ?_, ?_⟩
  · rcases hH.1 with (h | h) | h
    · exact h ▸ rootOk
    · exact (lockOk H h).elim id fun h' => le_antisymm h' rootH ▸ rootOk
    · exact h.1
  · rcases hH.1 with (h | h) | h
    · exact h ▸ (lockOk X hX).elim (fun h => Or.inr h.1) Or.inl
    · exact hlock X H hX h
    · exact (h.2.2 X hX).symm
  · rcases hH.1 with (h | h) | h
    · exact h ▸ Or.inr hr'
    · exact hl H h
    · exact maj C H hC h.2.1
  · exact hH.1.elim (fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h.2.1)

end Consensus.Layers.Modules
end
