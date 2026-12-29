module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyCorrect
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Dynamic
import ConsensusLeanLayers.Slots.ChangesOccur
import ConsensusLeanLayers.Slots.ChangingEpbsProof
import ConsensusLeanLayers.Slots.ChangingGoldilocksProof
import ConsensusLeanLayers.Slots.ChangingOccurs
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Rotation
import ConsensusLeanLayers.Slots.EpbsRunFinalProof

public section

/-! # The certified situations of a changing validator set occur, from the layers

`goldilocks_occurs` proves the clauses of the certified `GoldilocksDynamicCorrect` about occurrence,
word for word. The runs are those of the library. What they need of the protocol, that transactions
get in while many sleep and that requests become final when all is well, comes from the layers.

`epbs_situations_occur` and `epbs_changes_occur` do the same for the certified
`EpbsDynamicCorrect`. -/

namespace Consensus.Layers.Slots.Changing

open Consensus Model Goldilocks.DynastyRule Goldilocks.TableRule

section
open Goldilocks Goldilocks.AsChainShape

/-- **The situations and the changes of Goldilocks with dynasties occur.** -/
theorem goldilocks_occurs (S : Setup) :
    let L := goldilocksLeaders (withDynasties S)
    let W := views dynasty (goldilocksHost (withDynasties S))
    let K₀ := goldilocksSleepyAdvert (withDynasties S)
    (∀ (V : Type) [Fintype V] [DecidableEq V], K₀.params.Room (Fintype.card V) →
      SleepyOccurs L K₀ (Dynamic.regimes K₀ W) V) ∧
    ∀ A : ContractAssumptions (withDynasties S),
      let K := goldilocksAdvert A
      let D := fun i => 4 * K.params.latency .final i
      ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
        Occurs L K (Dynamic.regimes K W) V ∧ Dynamic.ChangesOccur L K W D V :=
  have h := goldilocks_occurs_of (withDynasties S) dynasty (sleepyCorrect rfl)
  ⟨h.1, fun A V _ _ hr => ⟨h.2 A V hr,
    goldilocks_changes_of rfl dynasty_handsOver (by decide) dynasty_settles A hr
      fun hn rho hv hd i =>
        (goldilocks_healthyRows rfl dynasty_handsOver A hn rho hv hd i 0).1⟩⟩

end

open EpbsGoldilocks in
/-- **The situations of ePBS with dynasties occur, and good slots do**, whatever the timeout. -/
theorem epbs_situations_occur (ep : EpbsParams) :
    let ep' := EpbsGoldilocks.withDynasties ep
    let K := epbsAdvert ep'
    ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
      let R := Dynamic.regimes K (views dynasty (epbsHost ep'))
      Occurs (epbsLeaders ep') K R V ∧ GoodSlotsOccur ep' R V :=
  fun V _ _ hr => epbs_occurs_of (EpbsGoldilocks.withDynasties ep) dynasty rfl V hr

open EpbsGoldilocks EpbsRun in
/-- **The changes of ePBS with dynasties occur**, at the timeout of the healthy guarantees. -/
theorem epbs_changes_occur (ep : EpbsParams) (ht : 3 * ep.fgSlots ≤ ep.timeout) :
    let ep' := EpbsGoldilocks.withDynasties ep
    let K := epbsAdvert ep'
    let D := fun i => 4 * K.params.latency .final i
    ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
      Dynamic.ChangesOccur (epbsLeaders ep') K (views dynasty (epbsHost ep')) D V :=
  fun _ _ _ hr =>
    epbs_changes_of (ep := EpbsGoldilocks.withDynasties ep) rfl dynasty_handsOver (by decide)
      dynasty_settles hr fun hn rho hv hd i =>
        epbs_healthyRows (ep := EpbsGoldilocks.withDynasties ep) rfl dynasty_handsOver
          (two_of_three (ep := EpbsGoldilocks.withDynasties ep) ht) hn rho hv hd i 0

end Consensus.Layers.Slots.Changing

/-- info: 'Consensus.Layers.Slots.Changing.goldilocks_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.Changing.goldilocks_occurs

/-- info: 'Consensus.Layers.Slots.Changing.epbs_situations_occur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.Changing.epbs_situations_occur

/-- info: 'Consensus.Layers.Slots.Changing.epbs_changes_occur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.Changing.epbs_changes_occur
end
