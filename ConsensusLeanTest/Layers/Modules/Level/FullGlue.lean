module
public import ConsensusLeanTest.Layers.Modules.Level.Full
public import ConsensusLeanTest.Layers.Modules.Chain.CombineGlue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.LifetimeGlue
public import ConsensusLeanTest.Layers.Modules.Feature.WeightsGlue
public import ConsensusLeanTest.Layers.Modules.Feature.TwoProposalsObligations

public section

/-! # The claims of the combination follow from the obligations -/

namespace Consensus.Layers.Modules.Full

theorem claims (head : Chain.HeadExists) (start : Chain.SafeFromStart)
    (again : Chain.SafeAgain) (survives : Chain.SurvivesOutage) (progress : TwoProposals.Progress)
    (fits : Slow.Fits) (steady : Slow.Steady) : Claims := by
  intro V B _ _ _ weight k l hl hk D calm
  have hD := measure_weigh weight
  have back : D.locks.Backed l := (Slow.backed (k := k) (by omega)).upTo
  have safe := fun r : CoLed D => (start V B D l hD back r.chain r.follows
    (.simple hD r.follows)).1.or
    (again V B D k l (by omega) hk hD back Slow.rooted.upTo r.chain r.follows
      (.simple hD r.follows) (.simple hD r.follows))
  exact offers head survives hD (by omega) hk ((Slow.sound fits steady (by omega) hD).upTo hk)
    (Slow.covers.upTo hk) (·.follows) safe fun r =>
      progress V B D _ hD r (safe r) (.simple hD r.follows)
      (.simple hD r.follows _) calm_good

end Consensus.Layers.Modules.Full
end
