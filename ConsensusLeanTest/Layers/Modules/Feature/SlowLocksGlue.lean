module
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksObligations
public import ConsensusLeanTest.Layers.Modules.Chain.Glue
public import ConsensusLeanTest.Layers.Modules.Chain.ReadingGlue

public section

/-! # The laws of slow locks, and what a chain with these locks alone offers -/

namespace Consensus.Layers.Modules.Slow

section Laws

variable {V B : Type} [PartialOrder B] {k : Nat}

theorem rooted : (slow k : LockRule V B).Rooted k := fun _ _ _ _ _ hX => hX.1

theorem backed (hk : 1 ≤ k) : (slow k : LockRule V B).Backed k := fun _ _ j _ _ hX =>
  ⟨hX.2, hX.1.2 j (by omega) le_rfl⟩

theorem shrinks : (slow k : LockRule V B).Shrinks := fun _ _ _ _ _ h _ hX => ⟨hX.1, h.trans hX.2⟩

theorem covers [OrderBot B] {D : Design V B} {during : Run V B → Prop} :
    (slow k : LockRule V B).Covers D during k k := fun _ _ _ _ _ _ _ h _ hs _ _ => ⟨h, hs⟩

end Laws

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat}

theorem sound (fits : Fits) (steady : Steady) (hk : 2 ≤ k) {D : Design V B}
    (hD : ∀ s, Measure (D.size s)) : (slow k : LockRule V B).Sound D (fun _ => True) k :=
  ⟨backed (by omega), shrinks, fits V B k hk, steady V B k D hD⟩

/-- Safety, with any way to count. -/
theorem safe (start : Chain.SafeFromStart) (again : Chain.SafeAgain) (hk : 2 ≤ k)
    {size : Nat → Set V → Nat} (hD : ∀ s, Measure (size s)) {r : Run V B}
    (hr : r.Follows (.simple size (slow k))) :
    r.SafeIn (recovering (.simple size (slow k)) (2 * k - 2)) :=
  (start V B _ k hD (backed (by omega)) r hr (.simple hD hr)).1.or <| by
    have := again V B (.simple size (slow k)) k k (by omega) le_rfl hD (backed (by omega)) rooted
      r hr (.simple hD hr) (.simple hD hr)
    rwa [← Nat.two_mul] at this

/-- Survival of outages, with any way to count. -/
theorem lasts (survives : Chain.SurvivesOutage) (fits : Fits) (steady : Steady) (hk : 2 ≤ k)
    {size : Nat → Set V → Nat} (hD : ∀ s, Measure (size s)) {r : Run V B}
    (hr : r.Follows (.simple size (slow k))) :
    r.SurvivesIn (.simple size (slow k)) k k :=
  survives V B _ _ k k (by omega) le_rfl hD (sound fits steady hk hD) covers r hr trivial
    (.simple hD hr)

end Consensus.Layers.Modules.Slow
end
