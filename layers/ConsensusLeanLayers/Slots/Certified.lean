module
public import ConsensusLeanLayers.Slots.EpbsRunFinal
public import ConsensusLeanLayers.Slots.TodayRunFinal
import ConsensusLeanLayers.Slots.EpbsCorrect
import ConsensusLeanLayers.Slots.EpbsRunFinalProof
import ConsensusLeanLayers.Slots.TodayRunCorrect
import ConsensusLeanLayers.Slots.TodayRunFinalProof
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Accountable
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Instances.Goldilocks.Proofs.Always.Main

public section

/-! # The certified statements from the layers

`goldilocksCorrect` and `epbsCorrect` prove the certified statements `GoldilocksCorrect` and
`EpbsCorrect` word for word. Nothing here is certified: it shows how far the layers could replace
the proofs of the library.

* **What holds on every run** (`AlwaysCorrect`) comes from the library, `goldilocks_always` and
  `epbs_always`. These proofs stay: they also cover forged signatures, and the levels say nothing
  about messages and keys.
* **The sleepy, the outage and the healthy situation** come from the layers.

The certified statements for changing validator sets are in `Slots/CertifiedDynamic`, and that the
situations occur is in `Slots/CertifiedOccurs`. -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks

/-! ## Goldilocks -/

section
open Goldilocks Goldilocks.AsChainShape TodayRun

/-- Both situations, on one run without a forgery or a collision. -/
private theorem goldilocks_run {S : Setup}
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Run (compiled (goldilocks S)) E}
    (hv : rho.ExecutionValid) (hd : ¬ rho.HashCollision) (hq : S.Stock) :
    SleepyRun (shapeLeaders S) (goldilocksSleepyAdvert S) rho
      (Sleepy (goldilocksSleepyAdvert S) rho) (Outage (goldilocksSleepyAdvert S) rho) ∧
    ∀ A : HealthyAssumptions S, let K := healthyAdvert A
      HealthyRun (shapeLeaders S) K rho (Healthy K rho) := by
  have hc : Clean S rho S.optimistic :=
    ⟨⟨hv.toStructuralValid, hv.unforged, hd, rfl⟩, hq⟩
  exact ⟨engineSleepyCorrect hc, fun A => (engineComplete A hc).healthy⟩

/-- **Goldilocks is correct when healthy for every pattern of leaders that comes in time**, at the
numbers of `healthyAdvert A`. The certified assumptions are the case of four leaders, two of whose
distances fit into a timeout. With leaders closer to each other a shorter timeout is enough. -/
theorem goldilocksHealthyCorrect (S : Setup) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (A : HealthyAssumptions S) : HealthyCorrect (goldilocksLeaders S) (healthyAdvert A) :=
  (iff_compiled S fun _ L => HealthyCorrect L (healthyAdvert A)).2
    fun _ _ _ _ _ hs => or_failure_of_valid hs fun hv hd => (goldilocks_run hv hd ⟨hq⟩).2 A

/-- **Its final ledger is live on every healthy run whose leaders come in time**, wherever their
slots are, as with leaders drawn at random. -/
theorem goldilocksFinalTimely (S : Setup) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (A : HealthyAssumptions S) {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (rho : Run (goldilocksFamily S) E) (hs : rho.StructuralValid) (X : (healthyAdvert A).Idx)
    (gst : Time) (healthy : Healthy (healthyAdvert A) rho gst)
    (led : LedInTime rho.point rho.key (fun s => rho.sel ((goldilocksLeaders S).role (pubOf E) s))
      ((goldilocksLeaders S).grid (pubOf E)) A.finalSlots S.δt A.span X.1 1
      (delays rho (healthyAdvert A).params.catchUp) (readyFrom (healthyAdvert A) rho gst)
      rho.horizon) :
    (reads rho).TxLive (delays rho (healthyAdvert A).params.catchUp) .finalized
        (healFrom (healthyAdvert A) rho .final X gst)
        (delays rho ((healthyAdvert A).params.latency .final X)) ∨
      rho.Forgery ∨ rho.HashCollision := by
  refine (iff_compiled S fun F L => ∀ rho : Run F E, rho.StructuralValid →
    Healthy (healthyAdvert A) rho gst →
    LedInTime rho.point rho.key (fun s => rho.sel (L.role (pubOf E) s)) (L.grid (pubOf E))
      A.finalSlots S.δt A.span X.1 1 (delays rho (healthyAdvert A).params.catchUp)
      (readyFrom (healthyAdvert A) rho gst) rho.horizon →
    (reads rho).TxLive (delays rho (healthyAdvert A).params.catchUp) .finalized
        (healFrom (healthyAdvert A) rho .final X gst)
        (delays rho ((healthyAdvert A).params.latency .final X)) ∨
      rho.Forgery ∨ rho.HashCollision).2 (fun rho hs healthy led => ?_) rho hs healthy led
  refine or_failure_of_valid hs fun hv hd => ?_
  simp only [shapeLeaders_role, shapeLeaders_grid] at led
  exact engineFinalTimely (on := S.optimistic) A X gst
    ⟨⟨hv.toStructuralValid, hv.unforged, hd, rfl⟩, ⟨hq⟩⟩ healthy led

/-- **The certified statement of Goldilocks**, from the layers and from what the library proves of
every run. -/
theorem goldilocksCorrect : GoldilocksCorrect := by
  refine ⟨fun c => by cases c <;> rfl, fun S hq => ⟨fun V _ _ E rho hs =>
    goldilocks_always rho hs (goldilocks_finalAccountable hq rho hs), ?_, fun A =>
      ⟨⟨rfl, rfl, rfl⟩, ?_⟩⟩⟩
  · refine (iff_compiled S fun _ L => SleepyCorrect L (goldilocksSleepyAdvert S)).2
      fun V _ _ E rho hs => or_failure_of_valid hs fun hv hd => ?_
    exact (goldilocks_run hv hd ⟨hq⟩).1
  · exact goldilocksHealthyCorrect S hq A.healthy

end

/-! ## ePBS -/

section
open EpbsGoldilocks EpbsRun

/-- **ePBS is correct when healthy at a shorter timeout** too: two FG distances and at least six
slots, at the certified numbers. The certified statement asks for three distances. -/
theorem epbsHealthyCorrect (ep : EpbsParams) (hq : ∀ gp, ep.quorum gp = .stock gp.n gp.hn)
    (h2 : 2 * ep.fgSlots ≤ ep.timeout) (h6 : 6 ≤ ep.timeout) :
    EpbsHealthyCorrect ep (regimes (epbsAdvert ep)) := fun V _ _ E rho hs =>
  or_failure_of_valid hs fun hv hd => by
    rcases isEmpty_or_nonempty V with _ | _
    · exact ⟨fun _ _ _ _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩,
        fun _ => Goldilocks.TableRule.healthyRun_empty⟩
    · exact engineHealthyCorrect (r := ⟨E, rho⟩) ⟨⟨hv.toStructuralValid, hv.unforged, hd⟩, hq⟩ h2 h6

/-- **Its final ledger is live on every healthy run whose leaders come in time**, wherever their
slots are, as with leaders drawn at random, if good slots recur. The timeout may be one FG distance,
if it is at least six slots. -/
theorem epbsFinalTimely (ep : EpbsParams) (hq : ∀ gp, ep.quorum gp = .stock gp.n gp.hn)
    (h1 : ep.fgSlots ≤ ep.timeout) (h6 : 6 ≤ ep.timeout) {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (rho : Run (epbsFamily ep) E) (hs : rho.StructuralValid) (X N : ℕ+) (L : Nat)
    (gst : Time) (healthy : Healthy (epbsAdvert ep) rho gst)
    (led : LedTimely (ep := ep) ⟨E, rho⟩ L X gst)
    (good : GoodSlotsOn rho N (readyFrom (epbsAdvert ep) rho gst) rho.horizon) :
    (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) .finalized
        (healFrom (epbsAdvert ep) rho .final X gst) (delays rho (4 * ((N : Nat) + X + L) + 3)) ∨
      rho.Forgery ∨ rho.HashCollision :=
  or_failure_of_valid hs fun hv hd => by
    rcases isEmpty_or_nonempty V with _ | _
    · exact fun _ _ _ _ _ _ v => isEmptyElim v
    · exact engineFinalTimely (r := ⟨E, rho⟩) X N L gst
        ⟨⟨hv.toStructuralValid, hv.unforged, hd⟩, hq⟩ h1 h6 healthy led good

/-- **The certified statement of ePBS**, from the layers and from what the library proves of every
run. -/
theorem epbsCorrect : EpbsCorrect := by
  refine ⟨fun c => by cases c <;> rfl, fun ep hq => ?_⟩
  have : ep.Stock := ⟨hq⟩
  refine ⟨fun V _ _ _ rho hs => epbs_always rho hs (epbs_finalAccountable rho hs), ⟨rfl, rfl, rfl⟩,
    fun V _ _ E rho hs => or_failure_of_valid hs fun hv hd => ?_, fun ht =>
      epbsHealthyCorrect ep hq (by omega) (by have := ep.two_le_fgSlots; omega)⟩
  rcases isEmpty_or_nonempty V with _ | _
  · exact ⟨fun _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩,
      fun _ => Goldilocks.TableRule.sleepyRun_empty⟩
  · exact engineSleepyCorrect ⟨E, rho⟩ ⟨⟨hv.toStructuralValid, hv.unforged, hd⟩, hq⟩

end

end Consensus.Layers.Slots

/-- info: 'Consensus.Layers.Slots.goldilocksCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.goldilocksCorrect

/-- info: 'Consensus.Layers.Slots.epbsHealthyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.epbsHealthyCorrect

/-- info: 'Consensus.Layers.Slots.epbsFinalTimely' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.epbsFinalTimely

/-- info: 'Consensus.Layers.Slots.epbsCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.epbsCorrect

/-- info: 'Consensus.Layers.Slots.goldilocksHealthyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.goldilocksHealthyCorrect

/-- info: 'Consensus.Layers.Slots.goldilocksFinalTimely' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.goldilocksFinalTimely
end
