module
public import ConsensusLeanTest.Layers.Modules.Level.ShortLocks
public import ConsensusLeanTest.Layers.Modules.Chain.CombineGlue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.LifetimeGlue
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations

public section

/-! # The claims with another lifetime follow from the obligations -/

namespace Consensus.Layers.Modules.ShortLocks

theorem claims (head : Chain.HeadExists) (start : Chain.SafeFromStart) (again : Chain.SafeAgain)
    (survives : Chain.SurvivesOutage) (progress : Proposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) : Claims := by
  intro V B _ _ _ k l hl hk D calm
  have hD : ∀ s, Measure (D.size s) := fun _ => measure_ncard
  have back : D.locks.Backed l := (Slow.backed (k := k) (by omega)).upTo
  have safe := fun r : Led D => (start V B D l hD back r.chain r.follows
    (.simple hD r.follows)).1.or
    (again V B D k l (by omega) hk hD back Slow.rooted.upTo r.chain r.follows
      (.simple hD r.follows) (.simple hD r.follows))
  exact offers head survives hD (by omega) hk ((Slow.sound fits steady (by omega) hD).upTo hk)
    (Slow.covers.upTo hk) (·.follows) safe fun r =>
      progress V B D _ hD r (safe r) (.simple hD r.follows)
      (.simple hD r.follows _) calm_good

end Consensus.Layers.Modules.ShortLocks
end
