module
public import ConsensusLeanTest.Layers.Modules.Feature.WalkObligations
public import ConsensusLeanTest.Layers.Modules.Chain.ReadingGlue

public section

/-! # The walk has a reading, in which nothing sets results and heads apart -/

namespace Consensus.Layers.Modules.Walk

variable {V B : Type} [PartialOrder B] {rank : B → Nat}

/-- There is at most one step from a block. -/
theorem unique {size : Set V → Nat} {votes : Votes V B} :
    Relator.RightUnique (Step rank size votes) := fun X Y Z h h' => by
  by_contra hn
  have h1 := h.2.2 Z h'.1 fun e => hn e.symm
  have h2 := h'.2.2 Y h.1 hn
  omega

theorem le_of_walk {size : Set V → Nat} {votes : Votes V B} {X Y : B}
    (h : Relation.ReflTransGen (Step rank size votes) X Y) : X ≤ Y := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1.le

/-- A walk that ends has passed every other walk from the same start. -/
theorem ends {size : Set V → Nat} {votes : Votes V B} {X Y H : B}
    (h : Relation.ReflTransGen (Step rank size votes) X Y)
    (h' : Relation.ReflTransGen (Step rank size votes) X H)
    (last : ∀ Y, ¬ Step rank size votes H Y) : Relation.ReflTransGen (Step rank size votes) Y H :=
  (Relation.ReflTransGen.total_of_right_unique unique h h').elim id fun h => by
    rcases h.cases_head with rfl | ⟨Z, h1, -⟩
    · exact .refl
    · exact absurd h1 (last Z)

variable [OrderBot B] {size : Nat → Set V → Nat} {ρ : LockRule V B} {r : Run V B}

theorem reaches (passes : Passes) (hs : ∀ s, Measure (size s))
    (tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) (fin : ∀ X : B, {Y | Y ≤ X}.Finite) {v : V}
    {s : Nat} {votes : Votes V B} {H C : B} (hH : r.WalkHead rank size v s votes H)
    (hC : Majority (size s) votes votes C) (hX : ∀ X, r.Locked v (s + 1) X → OneChain C X) :
    C ≤ H := by
  obtain ⟨X, h1, -, h2, h3⟩ := hH
  have one : OneChain C X := h1.elim (fun h => h ▸ Or.inr bot_le) (hX X)
  exact one.elim (·.trans (le_of_walk h2)) fun h =>
    le_of_walk (ends (passes V B rank _ (hs s) tree fin votes X C h hC) h2 h3)

/-- The reading. All but the head is as in the simple design. -/
def reading (passes : Passes) (hs : ∀ s, Measure (size s)) (fin : ∀ X : B, {Y | Y ≤ X}.Finite)
    (h : r.Follows (.walking rank size ρ)) : r.Reading (.walking rank size ρ) where
  floor _ _ := ⊥
  clear _ _ := True
  fromLock _ _ := Or.inl rfl
  isClear _ _ _ := trivial
  sound v s R C hR hC := by
    by_cases hv : v ∈ r.awake s
    · exact Or.inl ((h.results s v hv C).2 ⟨R, hR, hC⟩)
    · exact absurd ((h.asleep s v hv).symm.trans hR).symm (Option.some_ne_none R)
  complete s v hv C hC _ := (h.results s v hv C).1 hC
  locks _ _ _ _ := fun ⟨_, _, h1, h2, _⟩ X hX => (h1 X hX).trans (le_of_walk h2)
  reaches s v _ votes _ H hH C hC hX _ := reaches passes hs h.tree fin hH hC hX
  agrees s v _ w _ votes _ _ H H' := by
    have key : ∀ {X X' H H' : B}, X ≤ X' → Majority (size s) votes votes X' →
        Relation.ReflTransGen (Step rank (size s) votes) X H →
        (∀ Y, ¬ Step rank (size s) votes H Y) →
        Relation.ReflTransGen (Step rank (size s) votes) X' H' →
        (∀ Y, ¬ Step rank (size s) votes H' Y) → H = H' := fun hle hm h1 h2 h3 h4 =>
      have h5 := (passes V B rank _ (hs s) h.tree fin votes _ _ hle hm).trans h3
      (le_of_walk (ends h1 h5 h4)).antisymm (le_of_walk (ends h5 h1 h2))
    rintro ⟨X, h1, -, h2, h3⟩ ⟨X', h1', -, h2', h3'⟩ hm -
    have mX : Majority (size s) votes votes X := h1.elim
      (fun e => e ▸ (hm v (Or.inl rfl)).1) ((hm v (Or.inl rfl)).2 X)
    have mX' : Majority (size s) votes votes X' := h1'.elim
      (fun e => e ▸ (hm v (Or.inl rfl)).1) ((hm w (Or.inr rfl)).2 X')
    obtain ⟨Z, h4, h5⟩ := share (hs s) subset_rfl subset_rfl mX mX'
    exact (h.tree _ _ _ h4 h5).elim (fun hle => key hle mX' h2 h3 h2' h3')
      fun hle => (key hle mX h2' h3' h2 h3).symm

theorem plain (passes : Passes) (hs : ∀ s, Measure (size s)) (fin : ∀ X : B, {Y | Y ≤ X}.Finite)
    (h : r.Follows (.walking rank size ρ)) : (reading passes hs fin h).Plain :=
  ⟨fun _ _ => rfl, fun _ _ => trivial⟩

/-- **Without double votes the walk finds the simple head.** -/
theorem same (passes : Passes) (hs : ∀ s, Measure (size s))
    (tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) (fin : ∀ X : B, {Y | Y ≤ X}.Finite) {v : V}
    {s : Nat} {votes : Votes V B} (none : doubles votes = ∅) {H H' : B}
    (hH : r.WalkHead rank size v s votes H) (hH' : r.Head size v s votes H') : H = H' := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, h1, h2, h3, -⟩ := hH
    rcases h3.cases_tail with rfl | ⟨Y, h4, h5⟩
    · exact h1.elim (fun h => h ▸ bot_le) (hH'.aboveLocks _)
    · have hm : Majority (size s) votes votes H := by simpa [Majority, score, none] using h5.2.1
      exact hH'.aboveMajorities H hm fun Z hZ => Or.inr ((h2 Z hZ).trans (le_of_walk h3))
  · rcases hH'.isOne with rfl | h | h
    · exact bot_le
    · obtain ⟨X, -, h2, h3, -⟩ := hH
      exact (h2 _ h).trans (le_of_walk h3)
    · exact reaches passes hs tree fin hH h fun X hX => Or.inr (hH'.aboveLocks X hX)

end Consensus.Layers.Modules.Walk
end
