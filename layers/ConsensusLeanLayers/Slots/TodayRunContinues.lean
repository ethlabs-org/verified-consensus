module
public import ConsensusLeanLayers.Slots.TodayRunQuorum
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Continuation
import ConsensusLeanLayers.Slots.TodayRunCorrect
import ConsensusLeanLayers.Slots.Certified
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunHealthyProof
import ConsensusLeanLayers.Slots.TodayRunSleepyProof
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Continuation.ConvictedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks continues after healing, from the layers

`goldilocksContinues` proves `GoldilocksContinues` word for word. A run heals while everybody honest
is awake, and later honest validators fall asleep. The proof is the one of a healthy run: recovery
needs everybody awake only until the renewal, which is over by the heal point (`Service`). From
there on the slots stay good, since in every committee the ready members outnumber the faulty ones.

Of the quorums it uses (`Counted`):

* the faulty are never enough, since at the end of the run they are fewer than half;
* no two certificates disagree, since fewer than a third are convicted (`ConvictedBelow`);
* the honest are enough as long as the run is healthy. Later nothing is said about it, and nothing
  new needs to become final. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-- **The quorums of a run that hands over.** -/
private theorem counted_handover {A : HealthyAssumptions S} {gst T : Time} (hc : Clean S rho on)
    (h : Handover (healthyAdvert A) rho gst T) (hT : T ≤ rho.horizon) :
    Counted S rho hn T := by
  have := hc.quorum
  have hΔ := E.ΔAC_pos
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  constructor
  · refine noneAlone hc (few_faulty (c := delays rho (healthyAdvert A).params.catchUp)
      (W := delays rho (healthyAdvert A).params.ahead)
      (Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le) Finset.subset_union_left
      Finset.subset_union_right (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        (h.sleepy rho.horizon hT le_rfl)))
    exact_mod_cast Finset.card_union_le _ _
  · refine honestPass_stock hrun.time_nonneg fun t _ ht => ?_
    rw [honest_ncard (hn := hn) hc.toFaithful (ht.trans hT)]
    have h1 : ((rho.faultyAt T).card : ℚ) < 1 / 3 * (Fintype.card V : ℚ) := h.healthy.1
    have h2 : 3 * ((rho.faultyAt T).card : ℚ) < Fintype.card V := by linarith
    have h3 : 3 * (rho.faultyAt T).card < Fintype.card V := by exact_mod_cast h2
    have h4 := Nat.mul_le_mul_left 3 (Finset.card_le_card (rho.faultyAt_mono ht))
    change _ ≤ Fintype.card V - 1
    omega
  · exact (Obligations.Growing.chainConvictedBelow_at S rho hn hv h.convicted
      rho.horizon).certsAgree hrun
  · exact sameEntry_stock _ _ _

/-- What such a run gives from the layers. -/
private theorem handover_service {A : HealthyAssumptions S} {gst T : Time}
    (h : Handover (healthyAdvert A) rho gst T) (hT : T ≤ rho.horizon) :
    Service (healthyAdvert A) rho (delays rho (healthyAdvert A).params.committeeAhead) gst
      T ∧ 4 * E.ΔAC ≤ delays rho (healthyAdvert A).params.committeeAhead := by
  refine ⟨.of_handover rfl (by change 5 ≤ 6; omega) h hT, ?_⟩
  change 4 * E.ΔAC ≤ ((5 : Nat) : Time) * E.ΔAC
  have := E.ΔAC_pos
  push_cast
  linarith

/-- **Goldilocks continues after healing**, for every pattern of leaders that comes in time. -/
theorem goldilocksHealthyContinues (S : Setup) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (A : HealthyAssumptions S) : Continues (goldilocksLeaders S) (healthyAdvert A) := by
  have : S.Stock := ⟨hq⟩
  refine (iff_compiled S fun _ L => Continues L (healthyAdvert A)).2 (.of_healthy
    ((iff_compiled S fun _ L => HealthyCorrect L (healthyAdvert A)).1
      (goldilocksHealthyCorrect S hq A)) ?_ ?_)
  · intro V _ _ E rho hv hd gst T h hT cap hcap out hout X hheal hled
    have hc : Clean S rho S.optimistic := ⟨⟨hv.toStructuralValid, hv.unforged, hd, rfl⟩, this⟩
    obtain ⟨h1, h2⟩ := handover_service h hT
    rw [one_output hcap hout]
    exact serviceSafe hcap hc.toFaithful (fun _ => counted_handover hc h hT) h2 h1
      (fun _ => hheal) hled
  · intro V _ _ E rho hv hd gst T h hT cap hcap out hout X hheal hled
    have hc : Clean S rho S.optimistic := ⟨⟨hv.toStructuralValid, hv.unforged, hd, rfl⟩, this⟩
    obtain ⟨h1, h2⟩ := handover_service h hT
    rw [one_output hcap hout]
    exact serviceLive hcap hc.toFaithful (fun _ => counted_handover hc h hT) h2 h1
      (fun _ => hheal) hled

/-- **Goldilocks continues after healing**, from the layers. -/
theorem goldilocksContinues : GoldilocksContinues := fun S hq A =>
  goldilocksHealthyContinues S hq A.healthy

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.goldilocksContinues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.goldilocksContinues
end
