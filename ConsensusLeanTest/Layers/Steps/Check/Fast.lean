module
public import ConsensusLeanTest.Layers.Steps.Check.Chain
public import ConsensusLeanTest.Layers.Steps.FastLocks.Obligations

public section

/-! # A check of the obligations of fast locks

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Steps.FastLocks

open Chain

theorem mem_fast {V B : Type} [PartialOrder B] {size : Nat → Set V → Nat} {K : Nat → Set V} {c : Nat}
    {base : (Nat → Note V B) → Nat → Set B} {n : Nat → Note V B} {s : Nat} {X : B} (h : X ∈ fastOnly size K c base n s) :
    ∃ j, j + 2 ≤ s ∧ s ≤ j + c ∧ IsGreatest (HalfSupport size K n j) X ∧
      (∀ Y ∈ base n (j + 1), OneChain X Y) ∧ ∀ Y ∈ fastOnly size K c base n (j + 1), OneChain X Y := by
  rw [fastOnly] at h
  obtain ⟨j, h1, h⟩ := h
  exact ⟨j, h1, h⟩

theorem fast_mem {V B : Type} [PartialOrder B] {size : Nat → Set V → Nat} {K : Nat → Set V} {c : Nat}
    {base : (Nat → Note V B) → Nat → Set B} {n : Nat → Note V B} {s j : Nat} {X : B} (h1 : j + 2 ≤ s) (h2 : s ≤ j + c)
    (h : IsGreatest (HalfSupport size K n j) X ∧
      (∀ Y ∈ base n (j + 1), OneChain X Y) ∧ ∀ Y ∈ fastOnly size K c base n (j + 1), OneChain X Y) : X ∈ fastOnly size K c base n s := by
  rw [fastOnly]
  exact ⟨j, h1, h2, h⟩

theorem fastLocking : FastLocking := by
  intro V B _ _ size K c hold base ht hc hl hs
  have cross : ∀ n s, ∀ X ∈ base n s, ∀ Y ∈ fastOnly size K c base n s, OneChain Y X := by
    intro n s X hX Y hY
    obtain ⟨j, h1, h2, hg, hb, -⟩ := mem_fast hY
    obtain ⟨⟨R, hR, hYR⟩, -⟩ := hg.1
    rcases hs n s X hX j R h1 h2 hR with h | h
    · exact hb X h
    · exact ht _ _ _ hYR h
  have ff : ∀ n s, ∀ X ∈ fastOnly size K c base n s, ∀ Y ∈ fastOnly size K c base n s, OneChain X Y := by
    intro n s X hX Y hY
    obtain ⟨i, h1, h2, hx⟩ := mem_fast hX
    obtain ⟨j, h3, h4, hy⟩ := mem_fast hY
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · exact (hy.2.2 X (fast_mem (by omega) (by omega) hx)).symm
    · rw [hx.1.unique hy.1]; exact Or.inl le_rfl
    · exact hx.2.2 Y (fast_mem (by omega) (by omega) hy)
  refine ⟨fun n s X hX Y hY => ?_, fun n s X hX => ?_⟩
  · rcases hX with hX | hX <;> rcases hY with hY | hY
    · exact hl.chain n s X hX Y hY
    · exact (cross n s X hX Y hY).symm
    · exact cross n s Y hY X hX
    · exact ff n s X hX Y hY
  · rcases hX with hX | hX
    · exact hl.rests n s X hX
    · obtain ⟨j, h1, h2, hg, -⟩ := mem_fast hX
      exact ⟨j, h1, by omega, hg.1.1⟩

theorem slowSteady : SlowSteady := by
  intro V B _ _ k c hc n s X hX j R h1 h2 hR
  obtain ⟨i, h3, h4, h5, hw⟩ := hX
  rcases Nat.lt_or_ge i j with h | h
  · exact Or.inl ⟨i, by omega, by omega, h5, hw⟩
  · obtain ⟨R', hR', hX⟩ := hw j (by omega) h
    exact Or.inr (Option.some.inj (hR'.symm.trans hR) ▸ hX)

theorem fastBacked : FastBacked := by
  intro V B _ _ _ P r K c k hold life base hc h hch ho hB m e O v s X hX
  rcases hX with hX | hX
  · exact hB m e O v s X hX
  · obtain ⟨j, h1, h2, hg, -⟩ := mem_fast hX
    refine ⟨j, h1, by omega, hg.1.1, fun hmj => ⟨j, hmj.le, le_rfl, fun C hC => ?_⟩⟩
    by_contra hn
    have hsub : support (r.seen v j 2) (r.seen v j 6) X ⊆ r.others j := by
      rintro x ⟨⟨Y, hY, hXY⟩, -⟩
      obtain ⟨h3, h4⟩ := h.genuine v j 2 x Y hY
      refine h3.resolve_left fun hv => hn ?_
      exact h.tree _ _ _ (hC x hv) (hXY.trans (h4 hv).le)
    have h5 := hc.mono j _ _ hsub
    have h6 : P.size j (K j) ≤ 2 * P.size j (support (r.seen v j 2) (r.seen v j 6) X) := hg.1.2
    have := ho j
    omega

end Consensus.Layers.Steps.FastLocks
end
