module
public import ConsensusLeanLayers.Slots.Changing
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Dynamic

@[expose] public section

/-! # Goldilocks while its validator set changes: the statement

`GoldilocksChanging` has the sleepy and the healthy part of the certified `GoldilocksDynamicCorrect`
word for word. It leaves out what stays with the library: what holds on every run (`AlwaysCorrect`),
that each capability has an output, that the node counts with the sets that it shows, the optimal
fault tolerance of the contract, and the runs that show that the situations and changes occur. -/

namespace Consensus.Layers.Slots.Changing

open Consensus Consensus.Model Goldilocks Goldilocks.TableRule Goldilocks.DynastyRule
  Goldilocks.AsChainShape

/-- **Goldilocks keeps its guarantees while its validator set changes.** Sleepy and through an
outage they are those of a fixed set. Healthy they are too, and also every request to change the set
becomes final and takes effect by a deadline. The faulty are measured by weight, in the sets that a
block is tested by, at the moment when an honest node first takes this block. -/
def GoldilocksChanging : Prop := ∀ S : Setup,
  let L := goldilocksLeaders (withDynasties S)
  let W := views dynasty (goldilocksHost (withDynasties S))
  Dynamic.SleepyCorrect L (goldilocksSleepyAdvert (withDynasties S)) W ∧
    ∀ A : ContractAssumptions (withDynasties S),
      let K := goldilocksAdvert A
      Dynamic.HealthyCorrect L K W (lag 3 K)

end Consensus.Layers.Slots.Changing
end
