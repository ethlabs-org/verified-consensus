module
public import ConsensusLeanTest.Layers.Check.QuickClaims

public section

/-! # The claims, once every settled slot is a round

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}
  [works : way.Works k c committee Φ dom q r]

/-- **The claims, once every settled slot is such a round.** -/
theorem round_later {s lo C} (hC : Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C) : ∀ s' ≥ s, (∀ i, s ≤ i → i ≤ s' → Round k c committee way Φ dom q r i lo) → (r.outcome (wider k c committee way Φ dom q)).AllVoteFor (s' + 1) C := by
  intro s' h
  induction s', h using Nat.le_induction with
  | base => exact fun T => (T s le_rfl le_rfl).next hC
  | succ n hn ih => exact fun T => (T (n + 1) (by omega) le_rfl).next (Or.inl (Or.inl (ih fun i h1 h2 => T i h1 (by omega))))

theorem round_claims {life g lo : Nat} (T : ∀ s, (q.outcome (wider k c committee way Φ dom q) r).Settled life g s → Round k c committee way Φ dom q r s lo) :
    (q.outcome (wider k c committee way Φ dom q) r).Safe life g ∧ q.Safe (q.outcome (wider k c committee way Φ dom q) r) life g ∧ (way.led r (q.outcome (wider k c committee way Φ dom q) r)).Live life g := by
  have upto : ∀ {s s'}, (q.outcome (wider k c committee way Φ dom q) r).Settled life g s → (q.outcome (wider k c committee way Φ dom q) r).Settled life g s' → ∀ i, s ≤ i → i ≤ s' → Round k c committee way Φ dom q r i lo := fun hs hs' i h1 h2 =>
    T i ⟨fun j a b => hs'.1 j a (by omega), hs.2.1.trans h1, hs.2.2.imp id fun h => by omega⟩
  have all : ∀ {s s' C}, (q.outcome (wider k c committee way Φ dom q) r).Settled life g s → (q.outcome (wider k c committee way Φ dom q) r).Settled life g s' → s < s' → Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C → (r.outcome (wider k c committee way Φ dom q)).AllVoteFor s' C := by
    intro s s' C hs hs' h hC
    obtain ⟨n, rfl⟩ : ∃ n, s' = n + 1 := ⟨s' - 1, by omega⟩
    exact round_later hC n (by omega) fun i h1 h2 => upto hs hs' i h1 (by omega)
  have pair : ∀ {s s' C C'}, (q.outcome (wider k c committee way Φ dom q) r).Settled life g s → (q.outcome (wider k c committee way Φ dom q) r).Settled life g s' → Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C → Carried (wider k c committee way Φ dom q) q r s' C' ∨ r.Found s' C' → OneChain C C' := by
    have one : ∀ {s C C'}, (q.outcome (wider k c committee way Φ dom q) r).Settled life g s → Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C → Carried (wider k c committee way Φ dom q) q r s C' ∨ r.Found s C' → OneChain C C' := fun hs hC hC' =>
      (T _ hs).toTurn.solid_one (fun w => (T _ hs).solid hC _ ((T _ hs).root w _ (by omega))) hC hC'
    intro s s' C C' hs hs' hC hC'
    rcases Nat.lt_trichotomy s s' with h | rfl | h
    · exact one hs' (Or.inl (Or.inl (all hs hs' h hC))) hC'
    · exact one hs hC hC'
    · exact one hs hC (Or.inl (Or.inl (all hs' hs h hC')))
  have next : ∀ {s C}, (q.outcome (wider k c committee way Φ dom q) r).Settled life g s → Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C → (∀ s' ≥ s, (q.outcome (wider k c committee way Φ dom q) r).Settled life g s' → (r.outcome (wider k c committee way Φ dom q)).AllVoteFor (s' + 1) C) ∧
      ∀ s' > s, (q.outcome (wider k c committee way Φ dom q) r).Settled life g s' → ∀ w ∈ r.awake s', r.Confirms (wider k c committee way Φ dom q) w s' C := fun hs hC =>
    ⟨fun s' h hs' => round_later hC s' h (upto hs hs'), fun s' h hs' w hw => (T s' hs').confirms (all hs hs' h hC) hw⟩
  have shown : ∀ {s v C}, q.Shows v s C → Carried (wider k c committee way Φ dom q) q r s C ∨ r.Found s C := fun ⟨w, hw, h⟩ => Or.inl (Or.inr ⟨_, w, hw, h⟩)
  refine ⟨fun s v C hs hC => ?_, fun s v C hs hC => ?_, fun s p Q hs ho _ s' h1 h2 v hv => ?_⟩
  · have hC := (T s hs).confirmed hC
    exact ⟨(next hs hC).1, (next hs hC).2, fun s' v' C' hs' hC' => pair hs hs' hC ((T s' hs').confirmed hC')⟩
  · have hC := shown hC
    exact ⟨(next hs hC).1, (next hs hC).2, fun s' v' C' hs' hC' => pair hs hs' hC (hC'.elim (T s' hs').confirmed shown)⟩
  · have st : ∀ i, s < i → i ≤ s' → (q.outcome (wider k c committee way Φ dom q) r).Settled life g i := fun i a b => settled_upTo hs h2 (by omega) b
    have h3 : (r.outcome (wider k c committee way Φ dom q)).AllVoteFor (s + 1) Q.block := fun w hw => (works.leader s (T s hs) p Q ho w hw).ge
    refine (T s' (st s' h1 le_rfl)).confirms ?_ hv
    rcases Nat.lt_or_ge (s + 1) s' with h4 | h4
    · exact all (st (s + 1) (by omega) (by omega)) (st s' h1 le_rfl) h4 (Or.inl (Or.inl h3))
    · obtain rfl : s' = s + 1 := by omega
      exact h3

end

end Consensus.Layers.Optimistic
end
