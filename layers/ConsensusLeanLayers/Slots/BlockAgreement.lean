module
public import ConsensusLeanLayers.Slots.TodayRunCorrect
public import ConsensusLeanLayers.Slots.TodayRunQuorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit
import ConsensusLeanLayers.Slots.TodayRunHealthyProof
import ConsensusLeanLayers.Slots.TodayRunHealthySlots
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Offline
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # Goldilocks: ready users read blocks on one chain

The certified `sleepySafe` and `healedSafe` speak of the transactions that users read. Two chains
that differ only in empty blocks give the same transactions. Here the *blocks* agree: of any two
reads one is a prefix of the other, and what one user reads only grows. This holds of the available
and of the stable output, for users who are ready.

| | with any quorum rule | with the stock rule |
| --- | --- | --- |
| throughout a sleepy run | `sleepy_blocksAgree` | `sleepy_blocksAgree_stock` |
| from the heal point of a healthy run on | `healthy_blocksAgree` | `healthy_blocksAgree_stock` |

The situations are those of the certified statements. What a user reads is a list of block headers
(`chainTrace`), so this is about the chain shape that `goldilocksFamily` compiles. -/

namespace Consensus.Layers.Slots

open Consensus Consensus.Model Shape Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Goldilocks.TableRule TodayRun

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (rho : Run (compiled (goldilocks S)) E) (hv : rho.ExecutionValid) {cap : Capability}
  {g : schema.Id} (hc : cap ≠ .final) (hg : schema.output cap = some g)
include hv hc hg

/-- **In a sleepy run ready users read blocks on one chain, and never go back**, with any quorum
rule. -/
theorem sleepy_blocksAgree {M : Mechanism} (hS : S.quorum = M.quorum)
    (h : (weighted (goldilocksSleepyAdvert S) M (compiledHost S)).sleepy rho) :
    (chainTrace rho).ReadySafe (delays rho (goldilocksSleepyAdvert S).params.catchUp) g 0 ∨
      rho.HashCollision := by
  by_cases hd : rho.HashCollision
  · exact .inr hd
  rw [one_output hc hg]
  refine .inl (sleepyBlocks (on := S.optimistic) ⟨hv.toStructuralValid, hv.unforged, hd, rfl⟩
    (fun hn => ?_) h.1)
  have := compiled_faultyFail S hS rho hn hv hd (h.2 hn) rho.horizon
  rwa [goldilocksRunMap_trace, goldilocksRunMap_honest] at this

/-- **From the heal point of a healthy run on ready users read blocks on one chain, and never go
back**, with any quorum rule that hands over, if leaders come until then. -/
theorem healthy_blocksAgree {M : Mechanism} (hS : S.quorum = M.quorum) (hM : M.HandsOver)
    (A : HealthyAssumptions S) (X : (healthyAdvert A).Idx) (gst : Time)
    (h : (weighted (healthyAdvert A) M (compiledHost S)).healthy rho gst)
    (led : LedOn (shapeLeaders S) (healthyAdvert A) rho cap X
      (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho cap X gst)) :
    (chainTrace rho).ReadySafe (delays rho (healthyAdvert A).params.catchUp) g
      (healFrom (healthyAdvert A) rho cap X gst) ∨ rho.HashCollision := by
  by_cases hd : rho.HashCollision
  · exact .inr hd
  rw [one_output hc hg]
  exact .inl (serviceBlocks (on := S.optimistic) hc
    ⟨hv.toStructuralValid, hv.unforged, hd, rfl⟩ (fun hn =>
      let f := compiled_quorumFacts hS hM
        (K := healthyAdvert A)
        (Obligations.meetsObligations_optimalFaultTolerance S A).β_eq.le rho hn hv hd
        (h.2 hn) rho.horizon
      ⟨f.faulty, f.pass, f.agree, f.entry⟩) le_rfl (whole h.1) id led)

/-- **In a sleepy run ready users read blocks on one chain, and never go back.** -/
theorem sleepy_blocksAgree_stock [S.Stock] (h : Sleepy (goldilocksSleepyAdvert S) rho) :
    (chainTrace rho).ReadySafe (delays rho (goldilocksSleepyAdvert S).params.catchUp) g 0 ∨
      rho.HashCollision := by
  by_cases hd : rho.HashCollision
  · exact .inr hd
  have clean : Clean S rho S.optimistic :=
    { valid := hv.toStructuralValid
      signed := hv.unforged
      digests := hd
      quorum := inferInstance
      optimistic := rfl }
  rw [one_output hc hg]
  exact .inl (sleepyBlocks clean.toFaithful (fun _ => noneAlone_of_sleepy clean h) h)

/-- **From the heal point of a healthy run on ready users read blocks on one chain, and never go
back**, if leaders come until then. -/
theorem healthy_blocksAgree_stock [S.Stock] (A : HealthyAssumptions S)
    (X : (healthyAdvert A).Idx) (gst : Time) (h : Healthy (healthyAdvert A) rho gst)
    (led : LedOn (shapeLeaders S) (healthyAdvert A) rho cap X
      (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho cap X gst)) :
    (chainTrace rho).ReadySafe (delays rho (healthyAdvert A).params.catchUp) g
      (healFrom (healthyAdvert A) rho cap X gst) ∨ rho.HashCollision := by
  by_cases hd : rho.HashCollision
  · exact .inr hd
  have clean : Clean S rho S.optimistic :=
    { valid := hv.toStructuralValid
      signed := hv.unforged
      digests := hd
      quorum := inferInstance
      optimistic := rfl }
  rw [one_output hc hg]
  exact .inl (serviceBlocks hc clean.toFaithful (fun _ => quorate clean h) le_rfl
    (whole (healthy_service h)) id led)

end Consensus.Layers.Slots

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.sleepy_blocksAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.sleepy_blocksAgree

/-- info: 'Consensus.Layers.Slots.healthy_blocksAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.healthy_blocksAgree

/-- info: 'Consensus.Layers.Slots.sleepy_blocksAgree_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.sleepy_blocksAgree_stock

/-- info: 'Consensus.Layers.Slots.healthy_blocksAgree_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.healthy_blocksAgree_stock
end
