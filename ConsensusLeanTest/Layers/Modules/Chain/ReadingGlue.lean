module
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

public section

/-! # The simple results and heads have a reading, in which nothing sets them apart -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B]

/-- Two blocks with a majority of the same votes share a supporter. -/
theorem share {size : Set V → Nat} (hs : Measure size) {early early' all : Votes V B}
    (h : early ⊆ all) (h' : early' ⊆ all) {C E : B} (hC : Majority size early all C)
    (hE : Majority size early' all E) : ∃ X, C ≤ X ∧ E ≤ X := by
  have s1 : support early all C ⊆ heard all := fun _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, h hX⟩
  have s2 : support early' all E ⊆ heard all := fun _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, h' hX⟩
  obtain ⟨v, ⟨⟨X, hX, hCX⟩, hv⟩, ⟨Y, hY, hEY⟩, -⟩ :
      (support early all C ∩ support early' all E).Nonempty := by
    by_contra hn
    have h1 := hs.add (support early all C) (support early' all E)
    have h2 := hs.mono _ _ (Set.union_subset s1 s2)
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hs.empty] at h1
    unfold Majority at hC hE
    omega
  exact ⟨X, hCX, hv X Y (h hX) (h' hY) ▸ hEY⟩

/-- What is below a block with a majority has one too. -/
theorem Majority.mono {size : Set V → Nat} (hs : Measure size) {early all : Votes V B} {C E : B}
    (h : E ≤ C) (hC : Majority size early all C) : Majority size early all E :=
  hC.trans_le (Nat.mul_le_mul_left 2 (hs.mono _ _ fun _ ⟨⟨X, hX, hCX⟩, hv⟩ =>
    ⟨⟨X, hX, h.trans hCX⟩, hv⟩))

/-- Somebody voted for a block with a majority. -/
theorem Majority.voter {size : Set V → Nat} (hs : Measure size) {early all : Votes V B} {C : B}
    (hC : Majority size early all C) : ∃ x X, (x, X) ∈ early ∧ C ≤ X := by
  by_contra hn
  have h : support early all C = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨X, hX⟩, _⟩ =>
    hn ⟨x, X, hX⟩
  rw [Majority, h, hs.empty] at hC
  omega

variable [OrderBot B]

namespace Run.Reading

variable {r : Run V B} {size : Nat → Set V → Nat} {ρ : LockRule V B}

/-- The reading of a simple design. -/
def simple (hs : ∀ s, Measure (size s)) (h : r.Follows (.simple size ρ)) :
    r.Reading (.simple size ρ) where
  floor _ _ := ⊥
  clear _ _ := True
  fromLock _ _ := Or.inl rfl
  isClear _ _ _ := trivial
  sound v s R C hR hC := by
    by_cases hv : v ∈ r.awake s
    · exact Or.inl ((h.results s v hv C).2 ⟨R, hR, hC⟩)
    · exact absurd ((h.asleep s v hv).symm.trans hR).symm (Option.some_ne_none R)
  complete s v hv C hC _ := (h.results s v hv C).1 hC
  locks v s votes H hH := hH.aboveLocks
  reaches s v _ votes _ H hH C hC hX _ := hH.aboveMajorities C hC hX
  agrees s v _ w _ votes _ _ H H' h1 h2 hm _ := by
    have le : ∀ {v w : V} {H H' : B},
        (∀ X, r.Locked v (s + 1) X → Majority (size s) votes votes X) →
        (∀ X, r.Locked w (s + 1) X → Majority (size s) votes votes X) →
        r.Head size v s votes H → r.Head size w s votes H' → H ≤ H' := by
      intro v w H H' hv hw h1 h2
      have key : Majority (size s) votes votes H → H ≤ H' := fun hH =>
        h2.aboveMajorities H hH fun X hX => by
          obtain ⟨Y, h3, h4⟩ := share (hs s) subset_rfl subset_rfl hH (hw X hX)
          exact h.tree _ _ _ h3 h4
      exact h1.isOne.elim (fun h => h ▸ bot_le) fun h => key (h.elim (hv H) id)
    have hv := (hm v (Or.inl rfl)).2
    have hw := (hm w (Or.inr rfl)).2
    exact (le hv hw h1 h2).antisymm (le hw hv h2 h1)

theorem Plain.simple (hs : ∀ s, Measure (size s)) (h : r.Follows (.simple size ρ)) :
    (Reading.simple hs h).Plain := ⟨fun _ _ => rfl, fun _ _ => trivial⟩

theorem Plain.quiet {D : Design V B} {q : r.Reading D} (h : q.Plain)
    (p : Run V B → Nat → Nat → Prop) : q.Quiet p :=
  ⟨fun _ s _ v _ _ => h.floor v (s + 1) ▸ bot_le, fun _ _ _ _ _ => h.clear _ _⟩

theorem Quiet.simple (hs : ∀ s, Measure (size s)) (h : r.Follows (.simple size ρ))
    (p : Run V B → Nat → Nat → Prop) : (Reading.simple hs h).Quiet p := (Plain.simple hs h).quiet p

end Run.Reading

end Consensus.Layers.Modules
end
