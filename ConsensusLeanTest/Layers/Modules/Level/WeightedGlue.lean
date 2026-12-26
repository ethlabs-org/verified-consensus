module
public import ConsensusLeanTest.Layers.Modules.Level.Weighted
public import ConsensusLeanTest.Layers.Modules.Chain.CombineGlue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.WeightsGlue
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations

public section

/-! # The claims with weights follow from the obligations -/

namespace Consensus.Layers.Modules.Weighted

theorem claims (head : Chain.HeadExists) (start : Chain.SafeFromStart) (again : Chain.SafeAgain)
    (survives : Chain.SurvivesOutage) (progress : Proposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) : Claims := by
  intro V B _ _ _ weight k hk D calm
  have hD := measure_weigh weight
  have safe := fun r : Led D => Slow.safe start again hk hD r.follows
  exact offers head survives hD (by omega) le_rfl (Slow.sound fits steady hk hD) Slow.covers
    (·.follows) safe fun r => progress V B D _ hD r (safe r) (.simple hD r.follows)
      (.simple hD r.follows _) calm_good

end Consensus.Layers.Modules.Weighted
end
