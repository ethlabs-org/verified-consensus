module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyCorrect
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Dynamic
import ConsensusLeanLayers.Slots.ChangingCertified
import ConsensusLeanLayers.Slots.ChangingEpbsProof
import ConsensusLeanLayers.Slots.ChangingGoldilocksProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Rotation
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Effective
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Instances.Goldilocks.Proofs.TableRule.Main
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # The certified theorems for a changing validator set, from the layers

`goldilocksDynamicCorrect` and `epbsDynamicCorrect` prove the certified statements word for word.
The sleepy and the healthy guarantees, and that the situations and changes occur, come from the
layers. What holds on every run, whatever the network does, stays with the library. -/

namespace Consensus.Layers.Slots

open Consensus Model Goldilocks.TableRule Goldilocks.DynastyRule

/-- **Goldilocks is correct while its validator set changes.** -/
theorem goldilocksDynamicCorrect : Goldilocks.GoldilocksDynamicCorrect := by
  refine ⟨fun c => by cases c <;> rfl, fun S => ?_⟩
  have h := Changing.goldilocksChanging S
  have o := Changing.goldilocks_occurs S
  exact ⟨fun _ _ => ⟨rfl, Goldilocks.TableRule.host_counts rfl⟩,
    goldilocks_alwaysCorrect dynasty_handsOver (Goldilocks.DynastyRule.withDynasties S) rfl,
    h.1, o.1, fun A => ⟨Goldilocks.Obligations.meetsObligations_optimalFaultTolerance _ A.healthy,
      h.2 A, o.2 A⟩⟩

/-- **ePBS Goldilocks is correct while its validator set changes.** -/
theorem epbsDynamicCorrect : EpbsGoldilocks.EpbsDynamicCorrect := by
  refine ⟨fun c => by cases c <;> rfl, fun ep => ?_⟩
  have h := Changing.epbsChanging ep
  refine ⟨fun _ _ => ⟨rfl, EpbsGoldilocks.epbsHost_counts rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, h.1,
    Changing.epbs_situations_occur ep, fun ht =>
      ⟨(h.2 ht).1, (h.2 ht).2, Changing.epbs_changes_occur ep ht⟩⟩
  intro V _ _ E rho hs
  refine ⟨EpbsGoldilocks.epbs_always rho hs fun g hg => accountable_view
      (K := EpbsGoldilocks.epbsAdvert (EpbsGoldilocks.withDynasties ep)) rfl fun hn => ?_,
    requestsRead_view fun hn g hg => Or.inl fun v i _ => EpbsGoldilocks.epbs_read rho hn hg v i⟩
  by_cases hc : rho.HashCollision
  · exact Or.inr hc
  · exact Or.inl (EpbsGoldilocks.epbs_shared_accountable rfl dynasty_handsOver rho hn hs hc le_rfl
      hg)

end Consensus.Layers.Slots

/-- info: 'Consensus.Layers.Slots.goldilocksDynamicCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.goldilocksDynamicCorrect

/-- info: 'Consensus.Layers.Slots.epbsDynamicCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.epbsDynamicCorrect
end
