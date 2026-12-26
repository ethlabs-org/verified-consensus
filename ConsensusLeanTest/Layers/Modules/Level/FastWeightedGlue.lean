module
public import ConsensusLeanTest.Layers.Modules.Level.FastWeighted
public import ConsensusLeanTest.Layers.Modules.Level.FastGlue
public import ConsensusLeanTest.Layers.Modules.Feature.WeightsGlue

public section

/-! # The claims of the combination follow from the obligations -/

namespace Consensus.Layers.Modules.FastWeighted

theorem claims (head : Chain.HeadExists) (start : Chain.SafeFromStart)
    (survives : Chain.SurvivesOutage) (progress : Proposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) : Claims := fun _ _ _ _ _ weight _ _ _ hc hk =>
  WithFast.offers head start survives progress fits steady hc hk (measure_weigh weight)

end Consensus.Layers.Modules.FastWeighted
end
