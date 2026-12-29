module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.TableRule.Epbs
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Policy
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Goldilocks
import ConsensusLeanLayers.Slots.ChangesOccur
import ConsensusLeanLayers.Slots.ChangingEpbsProof
import ConsensusLeanLayers.Slots.ChangingGoldilocksProof
import ConsensusLeanLayers.Slots.ChangingOccurs
import ConsensusLeanLayers.Slots.EpbsRunFinalProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Effective
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Instances.Goldilocks.Proofs.TableRule.Main
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # Both protocols are correct with every policy that hands over and settles, from the layers

`goldilocks_with` and `epbs_with` are the certified theorems for dynasties with any policy `M` in
the place of dynasties. -/

namespace Consensus.Layers.Slots

open Consensus Model Goldilocks.TableRule Changing

variable {M : Mechanism} {r : Nat}

/-- **Goldilocks is correct while its validator set changes by `M`.** -/
theorem goldilocks_with (hM : M.HandsOver) (one : 1 ≤ r) (settles : M.Settles r) :
    GoldilocksWith M r := by
  refine ⟨fun c => by cases c <;> rfl, fun S => ?_⟩
  have o := goldilocks_occurs_of (withPolicy M S) M (sleepyCorrect rfl)
  exact ⟨fun _ _ => ⟨rfl, host_counts rfl⟩, goldilocks_alwaysCorrect hM (withPolicy M S) rfl,
    sleepyCorrect rfl, o.1, fun A =>
      ⟨Goldilocks.Obligations.meetsObligations_optimalFaultTolerance _ A.healthy,
        healthyCorrect_of rfl hM one settles A, fun V _ _ hr => ⟨o.2 A V hr,
          goldilocks_changes_of rfl hM one settles A hr fun hn rho hv hd i =>
            (goldilocks_healthyRows rfl hM A hn rho hv hd i 0).1⟩⟩⟩

open EpbsGoldilocks in
/-- **ePBS Goldilocks is correct while its validator set changes by `M`.** -/
theorem epbs_with (hM : M.HandsOver) (one : 1 ≤ r) (settles : M.Settles r) : EpbsWith M r := by
  refine ⟨fun c => by cases c <;> rfl, fun ep => ?_⟩
  have two (ht : 3 * ep.fgSlots ≤ ep.timeout) :=
    EpbsRun.two_of_three (ep := EpbsGoldilocks.withPolicy M ep) ht
  refine ⟨fun _ _ => ⟨rfl, epbsHost_counts rfl⟩, ⟨rfl, rfl, rfl⟩, ?_,
    epbs_sleepyCorrect (ep := EpbsGoldilocks.withPolicy M ep) rfl,
    fun V _ _ hr => epbs_occurs_of (EpbsGoldilocks.withPolicy M ep) M rfl V hr, fun ht =>
      have h := epbs_healthyCorrect (ep := EpbsGoldilocks.withPolicy M ep) rfl hM one settles
        (two ht)
      ⟨h.1, h.2, fun V _ _ hr =>
        epbs_changes_of (ep := EpbsGoldilocks.withPolicy M ep) rfl hM one settles hr
          fun hn rho hv hd i => Changing.epbs_healthyRows (ep := EpbsGoldilocks.withPolicy M ep)
            rfl hM (two ht) hn rho hv hd i 0⟩⟩
  intro V _ _ E rho hs
  refine ⟨epbs_always rho hs fun g hg => accountable_view
      (K := epbsAdvert (EpbsGoldilocks.withPolicy M ep)) rfl fun hn => ?_,
    requestsRead_view fun hn g hg => Or.inl fun v i _ => epbs_read rho hn hg v i⟩
  by_cases hc : rho.HashCollision
  · exact Or.inr hc
  · exact Or.inl (epbs_shared_accountable rfl hM rho hn hs hc le_rfl hg)

end Consensus.Layers.Slots

/-- info: 'Consensus.Layers.Slots.goldilocks_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.goldilocks_with

/-- info: 'Consensus.Layers.Slots.epbs_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.epbs_with
end
