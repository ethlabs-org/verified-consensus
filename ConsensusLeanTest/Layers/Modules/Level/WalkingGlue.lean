module
public import ConsensusLeanTest.Layers.Modules.Level.Walking
public import ConsensusLeanTest.Layers.Modules.Feature.WalkGlue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations

public section

/-! # The claims with a walk follow from the obligations -/

namespace Consensus.Layers.Modules.Walking

theorem claims (start : Chain.SafeFromStart) (again : Chain.SafeAgain)
    (survives : Chain.SurvivesOutage) (progress : Proposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) (passes : Walk.Passes) (heads : Walk.HeadExists) : Claims := by
  intro V B _ _ _ rank k hk _ fin D
  have hD : ∀ s, Measure (D.size s) := fun _ => measure_ncard
  have back : D.locks.Backed k := Slow.backed (by omega)
  let reading := fun r : Led D => Walk.reading passes hD fin r.follows
  have plain := fun r : Led D => Walk.plain passes hD fin r.follows
  have safe : ∀ r : Led D, r.chain.SafeIn (calm rank k) := fun r =>
    (start V B D k hD back _ r.follows (reading r)).1.or <| by
      have := again V B D k k (by omega) le_rfl hD back Slow.rooted _ r.follows (reading r)
        (plain r)
      rwa [← Nat.two_mul] at this
  have lasts := fun r : Led D => survives V B D _ k k (by omega) le_rfl hD
    (Slow.sound fits steady hk hD) Slow.covers _ r.follows trivial (reading r)
  exact ⟨((meets_calm safe).and (meets_due fun r => progress V B D _ hD r (safe r) (reading r)
      ((plain r).quiet _) calm_good)).and (meets_outage lasts),
    fun r => ⟨votes_follow (safe r) (lasts r), heads V B rank _ _ k hD back Slow.shrinks
      (fits V B k hk) r.follows.tree fin _ r.follows.writes⟩⟩

end Consensus.Layers.Modules.Walking
end
