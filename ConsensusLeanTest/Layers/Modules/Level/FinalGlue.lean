module
public import ConsensusLeanTest.Layers.Modules.Level.Final
public import ConsensusLeanTest.Layers.Modules.Feature.FinalityGlue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations

public section

/-! # The claims with finality follow from the obligations -/

namespace Consensus.Layers.Modules.Final

theorem claims (start : Chain.SafeFromStart) (again : Chain.SafeAgain)
    (survives : Chain.SurvivesOutage) (progress : Proposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) (accountable : Finality.Accountable)
    (stays : Finality.StaysOnChain) : Claims := by
  intro V B _ _ _ k hk
  have hD : ∀ s, Measure ((Paper.design k : Design V B).size s) := fun _ => measure_ncard
  have safe := fun r : Run V B k => Slow.safe start again hk (fun _ => measure_ncard) r.led.follows
  exact ⟨meets_final accountable (·.rules) (((meets_calm safe).and
      (meets_due fun r => progress V B _ _ hD r.led (safe r) (.simple hD r.led.follows)
        (.simple hD r.led.follows _) calm_good)).and
        (meets_outage fun r => Slow.lasts survives fits steady hk hD r.led.follows)),
    fun r => stays V B _ _ k k (by omega) le_rfl hD (Slow.sound fits steady hk hD) Slow.covers
      r.led.chain r.led.follows trivial (.simple hD r.led.follows) r.finality r.rules⟩

end Consensus.Layers.Modules.Final
end
