module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Headline
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.ChangesOccur
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Counted
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.FinalWindows
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Healthy
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Occurs
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Offline
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs

public section

/-! # Goldilocks with dynasties is correct

The rows of the property table hold on every valid run because the healthy, sleepy and outage proofs
of Goldilocks hold for any quorum rule. What is proved for dynasties is that a bound on the weight
of the tables in use gives the facts about the rule, and that finality keeps handing over, so that
requests take effect. -/

namespace Consensus.Goldilocks.DynastyRule
open Model TableRule AsChainShape

/-- **`GoldilocksDynastyCorrect` holds.** -/
theorem goldilocksDynastyCorrect : GoldilocksDynastyCorrect := by
  intro S A
  have ho := Obligations.meetsObligations_optimalFaultTolerance (withDynasties S) A
  have hα : (goldilocksAdvert A).params.α ≤ 1 / 3 := le_rfl
  have hf : schema.output .final = some Out.finalized := rfl
  refine ⟨⟨Obligations.meetsObligations_admissible (withDynasties S) A, ho, rfl, dynasty_forward,
    fun pub hn => ⟨rfl, (dynasty.quorum_rule _ _).symm⟩, fun V _ _ hn => ⟨fun E rho hv => ?_,
      fun hr => ⟨weighted_occurs (withDynasties S) A dynasty V hr,
        goldilocks_changesOccur S A V hn hr fun E rho hv hc i => ⟨fun service bound led => ?_,
          fun service bound led => ⟨_, _, by omega, by omega,
            goldilocks_freshFinal A rho hn hv hc service bound led⟩⟩⟩⟩⟩,
    fun V _ _ hn E rho hv g hg => goldilocks_shared_accountable S E hn hα rho hv hg⟩
  · have acc := fun g hg => goldilocks_shared_accountable S E hn
      (K := goldilocksAdvert A) (g := g) hα rho hv hg
    refine ⟨{
      nonFraming := goldilocks_nonFraming _ rho hv
      nested := goldilocks_nested _ rho hv
      finalMonotone := goldilocks_finalMonotone _ rho hv
      finalAccountable := fun g hg => (acc g hg).imp_left fun h => h.1.weight
      healthyLive := goldilocks_healthyLive S A rho hv
      sleepySafe := goldilocks_sleepySafe S A rho hn hv
      sleepyLive := goldilocks_sleepyLive S A rho hn hv
      healedSafe := goldilocks_healedSafe S A rho hv
      persists := goldilocks_persists S A rho hn hv }, {
      included := Or.inl (goldilocks_included _ E hn rho hv)
      read := fun g hg => (acc g hg).imp_left fun h _ _ hi _ hx => h.2.mem hi hx
      requested := fun i gst service bound led => (goldilocks_requested S E hn hα rho hv hf
        (goldilocks_healthyLive S A rho hv _ _ hf i gst ⟨service, fun _ => bound⟩ led)).imp_left
          requested_iff.1
      effective := fun i gst service bound led => ?_ }⟩
    by_cases hc : rho.HashCollision
    · exact Or.inr hc
    · exact Or.inl fun _ _ _ _ hu hj hr ht =>
        goldilocks_effective A rho hn hv hc service bound led hu hj hr ht
  · exact (goldilocks_requested S E hn hα rho hv hf
      (goldilocks_healthyLive S A rho hv _ _ hf i 0 ⟨service, fun _ => bound⟩ led)).resolve_right hc

end Consensus.Goldilocks.DynastyRule
end
