module
public import ConsensusLeanTest.Layers.Modules.Level.Paper
public import ConsensusLeanTest.Layers.Modules.Chain.Glue
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue

public section

/-! # The claims of the paper level follow from the obligations -/

namespace Consensus.Layers.Modules.Paper

theorem claims (start : Chain.SafeFromStart) (again : Chain.SafeAgain)
    (survives : Chain.SurvivesOutage) (progress : Proposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) : Claims := by
  intro V B _ _ _ k hk
  have safe := fun r : Led (design k : Design V B) =>
    Slow.safe start again hk (fun _ => measure_ncard) r.follows
  have lasts := fun r : Led (design k : Design V B) =>
    Slow.lasts survives fits steady hk (fun _ => measure_ncard) r.follows
  exact ⟨((meets_calm safe).and (meets_due fun r =>
      progress V B _ _ (fun _ => measure_ncard) r (safe r)
        (.simple (fun _ => measure_ncard) r.follows)
        (.simple (fun _ => measure_ncard) r.follows _) calm_good)).and (meets_outage lasts),
    fun r => votes_follow (safe r) (lasts r)⟩

end Consensus.Layers.Modules.Paper
end
