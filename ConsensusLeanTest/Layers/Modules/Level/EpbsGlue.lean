module
public import ConsensusLeanTest.Layers.Modules.Level.Epbs
public import ConsensusLeanTest.Layers.Modules.Feature.PayloadsObligations
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue

public section

/-! # The claims of ePBS on paper follow from the obligations -/

namespace Consensus.Layers.Modules.Epbs

theorem claims (start : Chain.SafeFromStart) (again : Chain.SafeAgain)
    (survives : Chain.SurvivesOutage) (progress : Payloads.Progress) (seen : Payloads.Seen)
    (fits : Slow.Fits) (steady : Slow.Steady) : Claims := by
  intro V B _ _ _ k hk
  have safe := fun r : Paid (design k : Design V B) =>
    Slow.safe start again hk (fun _ => measure_ncard) r.follows
  have lasts := fun r : Paid (design k : Design V B) =>
    Slow.lasts survives fits steady hk (fun _ => measure_ncard) r.follows
  exact ⟨((meets_calm safe).and (meets_due fun r =>
      progress V B _ _ (fun _ => measure_ncard) r (safe r)
        (.simple (fun _ => measure_ncard) r.follows)
        (.simple (fun _ => measure_ncard) r.follows _) calm_good)).and (meets_outage lasts),
    seen V B _ _ k (fun _ => measure_ncard) (Slow.backed (by omega))⟩

end Consensus.Layers.Modules.Epbs
end
