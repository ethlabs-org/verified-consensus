module
public import ConsensusLean.Instances.Goldilocks.Milestones.DynastyRule.Headline
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Split
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.ChangesOccur
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Counted
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.FinalWindows
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Healthy
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Occurs
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Offline
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Proofs.Always.Main
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # Goldilocks with dynasties is correct

The guarantees under the regimes hold because the healthy, sleepy and outage proofs
of Goldilocks hold for any quorum rule. What is proved for dynasties is that a bound on the weight
of the tables in use gives the facts about the rule, and that finality keeps handing over, so that
requests take effect. -/

namespace Consensus.Goldilocks.DynastyRule
open Model TableRule AsChainShape

/-- Goldilocks with dynasties is correct, with the guarantees in the groups of a fixed validator
set. -/
theorem goldilocksDynasty_split (S : Setup) (A : ContractAssumptions (withDynasties S)) :
    let L := goldilocksLeaders (withDynasties S)
    let K := goldilocksAdvert A
    let N := goldilocksHost (withDynasties S)
    Split.Correct (goldilocksTxs (withDynasties S)) L K dynasty (deadline K) N ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) (E : Env V)
      (rho : Model.Run (goldilocksFamily (withDynasties S)) E), rho.StructuralValid →
      ∀ g, schema.output .final = some g →
        (SharedAccountable K dynasty (N (Model.pubOf E) hn) rho g ∧
          ExactRead (N (Model.pubOf E) hn) rho g) ∨ rho.HashCollision := by
  have ho := Obligations.meetsObligations_optimalFaultTolerance (withDynasties S) A
  have hα : (goldilocksAdvert A).params.α ≤ 1 / 3 := le_rfl
  have hf : schema.output .final = some Out.finalized := rfl
  refine ⟨⟨Obligations.meetsObligations_admissible (withDynasties S) A, ho, rfl, dynasty_forward,
    fun pub hn => ⟨rfl, (dynasty.quorum_rule _ _).symm⟩, fun V _ _ hn => ⟨fun E rho hs => ?_,
      fun hr => ⟨weighted_occurs (withDynasties S) A dynasty V hr,
        goldilocks_changesOccur S A V hn hr fun E rho hv hc i => ⟨fun service bound led => ?_,
          fun service bound led => ⟨_, _, by omega, by omega,
            goldilocks_freshFinal A rho hn hv hc service bound led⟩⟩⟩⟩⟩,
    fun V _ _ hn E rho hs g hg => goldilocks_shared_accountable S E hn hα rho hs hg⟩
  · have acc := fun g hg => goldilocks_shared_accountable S E hn
      (K := goldilocksAdvert A) (g := g) hα rho hs hg
    refine ⟨goldilocks_always rho hs fun g hg => (acc g hg).imp_left fun h => h.1.weight, {
      included := or_failure_of_valid hs fun hv _ => goldilocks_included _ E hn rho hv
      read := fun g hg => (acc g hg).imp_left fun h _ _ hi _ hx => h.2.mem hi hx },
      or_failure_of_valid hs fun hv hc => ⟨{
        sleepySafe := fun cap g hcap hg h =>
          (goldilocks_sleepySafe S A rho hn hv cap g hcap hg h).resolve_right hc
        sleepyLive := fun cap g hcap hg i h led =>
          (goldilocks_sleepyLive S A rho hn hv cap g hcap hg i h led).resolve_right hc
        persists := fun g hg T b₀ b₁ h =>
          (goldilocks_persists S A rho hn hv g hg T b₀ b₁ h).resolve_right hc }, {
        healthyLive := fun cap g hg i gst h led =>
          (goldilocks_healthyLive S A rho hv cap g hg i gst h led).resolve_right hc
        healedSafe := fun cap g hcap hg i gst h led =>
          (goldilocks_healedSafe S A rho hv cap g hcap hg i gst h led).resolve_right hc }, {
        requested := fun i gst service bound led =>
          requested_iff.1 ((goldilocks_requested S E hn hα rho hv hf (goldilocks_healthyLive S A rho
            hv _ _ hf i gst ⟨service, fun _ => bound⟩ led)).resolve_right hc)
        effective := fun i gst service bound led _ _ _ _ hu hj hr ht =>
          goldilocks_effective A rho hn hv hc service bound led hu hj hr ht }⟩⟩
  · exact (goldilocks_requested S E hn hα rho hv hf
      (goldilocks_healthyLive S A rho hv _ _ hf i 0 ⟨service, fun _ => bound⟩ led)).resolve_right hc

/-- **`GoldilocksDynastyCorrect` holds.** -/
theorem goldilocksDynastyCorrect : GoldilocksDynastyCorrect := fun S A =>
  have h := goldilocksDynasty_split S A
  ⟨h.1.table, fun V _ _ hn E rho hv => h.2 V hn E rho hv.toStructuralValid⟩

end Consensus.Goldilocks.DynastyRule
end
