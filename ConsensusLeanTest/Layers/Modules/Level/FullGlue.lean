module
public import ConsensusLeanTest.Layers.Modules.Level.Full
public import ConsensusLeanTest.Layers.Modules.Chain.CombineGlue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.FastLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.LifetimeGlue
public import ConsensusLeanTest.Layers.Modules.Feature.WeightsGlue
public import ConsensusLeanTest.Layers.Modules.Feature.TwoProposalsObligations

public section

/-! # The claims of the combination follow from the obligations -/

namespace Consensus.Layers.Modules.Full

theorem claims (head : Chain.HeadExists) (start : Chain.SafeFromStart)
    (survives : Chain.SurvivesOutage) (progress : TwoProposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) : Claims := by
  intro V B _ _ _ weight committee k l c hl hk hc hck D
  have hD := measure_weigh weight
  have sound : D.locks.Sound D (fun r => True ∧ FewOthers (weigh weight) committee r) k :=
    ((Slow.sound fits steady (by omega) hD).upTo hk).and (Fast.sound hD hck)
  simp only [true_and] at sound
  have safe := fun r : CoLed D => start V B D k hD sound.backed r.chain r.follows
  exact offers head survives hD (by omega) hk sound (Slow.covers.upTo hk).and (·.follows) safe
    fun r => progress V B D _ hD r (safe r) fun g s h => ⟨h.2 s, h⟩

end Consensus.Layers.Modules.Full
end
