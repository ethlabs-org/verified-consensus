module
public import ConsensusLeanTest.Layers.Modules.Level.Fast
public import ConsensusLeanTest.Layers.Modules.Chain.CombineGlue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.FastLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations

public section

/-! # The claims with fast locks follow from the obligations -/

namespace Consensus.Layers.Modules.WithFast

/-- For any way to count. -/
theorem offers {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {committee : Nat → Set V}
    {k c : Nat} (head : Chain.HeadExists) (start : Chain.SafeFromStart)
    (survives : Chain.SurvivesOutage) (progress : Proposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) (hc : 2 ≤ c) (hk : c ≤ k) {size : Nat → Set V → Nat}
    (hs : ∀ s, Measure (size s)) :
    let D : Design V B := .simple size ((slow k).and (fast size committee c))
    Offers D (Led.chain (D := D)) (fromStart D) (Led.Due (fromStart D))
      (FewOthers size committee) k k := by
  intro D
  have sound : D.locks.Sound D (fun r => True ∧ FewOthers size committee r) k :=
    (Slow.sound fits steady (by omega) hs).and (Fast.sound hs hk)
  simp only [true_and] at sound
  have safe := fun r : Led D => (start V B D k hs sound.backed r.chain r.follows
    (.simple hs r.follows)).1
  exact Modules.offers head survives hs (by omega) le_rfl sound
    (Slow.covers.and fun _ _ => trivial) (·.follows) safe
    fun r => progress V B D _ hs r (safe r) (.simple hs r.follows)
      (.simple hs r.follows _) fun g s h => ⟨h.2 s, h⟩

theorem claims (head : Chain.HeadExists) (start : Chain.SafeFromStart)
    (survives : Chain.SurvivesOutage) (progress : Proposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) : Claims := fun _ _ _ _ _ _ _ _ hc hk =>
  offers head start survives progress fits steady hc hk fun _ => measure_ncard

end Consensus.Layers.Modules.WithFast
end
