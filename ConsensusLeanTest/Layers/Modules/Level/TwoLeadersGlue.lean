module
public import ConsensusLeanTest.Layers.Modules.Level.TwoLeaders
public import ConsensusLeanTest.Layers.Modules.Chain.CombineGlue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.TwoProposalsObligations

public section

/-! # The claims with two proposers follow from the obligations -/

namespace Consensus.Layers.Modules.TwoLeaders

theorem claims (head : Chain.HeadExists) (start : Chain.SafeFromStart) (again : Chain.SafeAgain)
    (survives : Chain.SurvivesOutage) (progress : TwoProposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) : Claims := by
  intro V B _ _ _ k hk D calm
  have hD : ∀ s, Measure (D.size s) := fun _ => measure_ncard
  have safe := fun r : CoLed D => Slow.safe start again hk hD r.follows
  exact offers head survives hD (by omega) le_rfl (Slow.sound fits steady hk hD) Slow.covers
    (·.follows) safe fun r => progress V B D _ hD r (safe r) (.simple hD r.follows)
      (.simple hD r.follows _) calm_good

end Consensus.Layers.Modules.TwoLeaders
end
