module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.ClaimReductionEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksClaimSuppliers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksLocal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Supply.Fields
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GuardIdle
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap

public section

/-! # The obligations of Goldilocks with a fixed validator set

`localSuppliers` gives, for every setup and so for every quorum rule, a valid run its local supplier
and the record `LocalClaimSuppliers` of its run map: each claim of the run is then one application
of a theorem of `ClaimReductionEdges`. the theorems after it state the claims that need a fact
about the rule. `meetsObligations_growing` adds the stock rule (`FixedSetSuppliers`) and collects
the claims. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Obligations Generic Simulation
open Blocks Shape
open Consensus.Model (pubOf)

variable (S : Setup) (A : ContractAssumptions S)

/-- **Every valid run has its suppliers**, for any quorum rule. -/
theorem localSuppliers {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) :
    ∃ (fgHold : Time) (C : ACCorrectLocal (goldilocksNode (S.params (pubOf E) hn))
        (fun v => v.val) fgHold),
      GoldilocksLocalData (S.params (pubOf E) hn) C (S.sign (pubOf E)) A.signGap A.releaseGap ∧
      LocalClaimSuppliers (goldilocksRunMap S rho hn hv)
        ((goldilocksRunMap_signer S rho hn hv).symm ▸ C) (K S A)
        (goldilocksOutagePolicy S rho hn hv) (goldilocksStoredReadContext S rho hn hv) := by
  obtain ⟨C, hC⟩ := goldilocksACCorrectLocal_of_healing
    (goldilocks_ac_healing (sp := S.params (pubOf E) hn) (sign := S.sign (pubOf E))
      (G := A.signGap) (Rg := A.releaseGap) (signGap_δt A))
  exact ⟨_, C, hC, goldilocks_localClaimSuppliers S A rho hn hv C hC⟩

section AnyRule
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
  (hv : rho.ExecutionValid)

/-- **Healthy liveness**, for any quorum rule. -/
theorem healthyLive_of_facts (cap : Capability) (g : schema.Id) (hg : schema.output cap = some g)
    (idx : (K S A).Idx) (gst : Time)
    (hH : HealthyFacts (goldilocksRunMap S rho hn hv) (K S A) gst)
    (hp : (Sys (goldilocks S) V).prog (shapeProgress (goldilocks S) V) (K S A) cap idx
      ((Sys (goldilocks S) V).ready (K S A) gst ⟨E, rho⟩) rho.horizon ⟨E, rho⟩) :
    ProposalLiveReady rho ((Sys (goldilocks S) V).cDur (K S A) ⟨E, rho⟩) g
      ((Sys (goldilocks S) V).heal (K S A) cap idx gst ⟨E, rho⟩)
      ((K S A).params.latency cap idx) ∨ rho.HashCollision :=
  let ⟨_, _, _, h⟩ := localSuppliers S A rho hn hv
  healthyLivenessReduction (by norm_num [CommitteeHalfFit, Params.standard]) hv h cap g hg idx gst
    hH hp

/-- **Healed safety**, for any quorum rule. -/
theorem healedSafe_of_facts (cap : Capability) (g : schema.Id)
    (hcap : cap = .available ∨ cap = .stable) (hg : schema.output cap = some g)
    (idx : (K S A).Idx) (gst : Time)
    (hH : HealthyFacts (goldilocksRunMap S rho hn hv) (K S A) gst)
    (hp : (Sys (goldilocks S) V).prog (shapeProgress (goldilocks S) V) (K S A) cap idx
      ((Sys (goldilocks S) V).ready (K S A) gst ⟨E, rho⟩)
      ((Sys (goldilocks S) V).heal (K S A) cap idx gst ⟨E, rho⟩) ⟨E, rho⟩) :
    (chainTrace rho).ReadySafe ((Sys (goldilocks S) V).cDur (K S A) ⟨E, rho⟩) g
      ((Sys (goldilocks S) V).heal (K S A) cap idx gst ⟨E, rho⟩) ∨ rho.HashCollision :=
  let ⟨_, _, _, h⟩ := localSuppliers S A rho hn hv
  healedSafetyReduction (by norm_num [CommitteeHalfFit, Params.standard]) hv h cap g hcap hg idx gst
    hH hp

/-- **Sleepy safety**, for any quorum rule. -/
theorem sleepySafe_of_faultyFail (cap : Capability) (g : schema.Id)
    (hcap : cap = .available ∨ cap = .stable) (hg : schema.output cap = some g)
    (hs : (Sys (goldilocks S) V).Sleepy (shapeProgress (goldilocks S) V).toExternal (K S A)
      ⟨E, rho⟩)
    (hF : FaultyFail (goldilocksRunMap S rho hn hv).trace (goldilocksRunMap S rho hn hv).honest
      rho.horizon) :
    (chainTrace rho).ReadySafe ((Sys (goldilocks S) V).cDur (K S A) ⟨E, rho⟩) g 0 ∨
      rho.HashCollision :=
  let ⟨_, _, _, h⟩ := localSuppliers S A rho hn hv
  sleepy_safety_reduction hv h cap g hcap hg hs hF

/-- **Sleepy liveness**, for any quorum rule. -/
theorem sleepyLive_of_faultyFail (cap : Capability) (g : schema.Id)
    (hcap : cap = .available ∨ cap = .stable) (hg : schema.output cap = some g)
    (idx : (K S A).Idx)
    (hs : (Sys (goldilocks S) V).Sleepy (shapeProgress (goldilocks S) V).toExternal (K S A)
      ⟨E, rho⟩)
    (hF : FaultyFail (goldilocksRunMap S rho hn hv).trace (goldilocksRunMap S rho hn hv).honest
      rho.horizon)
    (hp : (Sys (goldilocks S) V).prog (shapeProgress (goldilocks S) V) (K S A) cap idx 0
      rho.horizon ⟨E, rho⟩) :
    ProposalLiveReady rho ((Sys (goldilocks S) V).cDur (K S A) ⟨E, rho⟩) g 0
      ((K S A).params.latency cap idx) ∨ rho.HashCollision :=
  let ⟨_, _, _, h⟩ := localSuppliers S A rho hn hv
  sleepy_liveness_reduction hv h cap g hcap hg idx hs hF hp

/-- **Persistence through an outage**, for any quorum rule. -/
theorem persists_of_faultyFail (g : schema.Id) (hg : schema.output .stable = some g)
    (T b₀ b₁ : Time)
    (hs : (Sys (goldilocks S) V).Outage (shapeProgress (goldilocks S) V).toExternal (K S A) T b₀ b₁
      ⟨E, rho⟩)
    (hF : FaultyFail (goldilocksRunMap S rho hn hv).trace (goldilocksRunMap S rho hn hv).honest
      rho.horizon) :
    (chainTrace rho).ProtectedReadyFrom ((Sys (goldilocks S) V).cDur (K S A) ⟨E, rho⟩) g
      (resilienceTarget schema g) T ((Sys (goldilocks S) V).recoveryAt (K S A) b₁ ⟨E, rho⟩) ∨
      rho.HashCollision :=
  let ⟨_, _, _, h⟩ := localSuppliers S A rho hn hv
  persistenceReduction hv h g hg T b₀ b₁ hs hF

end AnyRule

/-- **The obligations of `goldilocks S`** at the coefficients `contract_coefficients S A`, for every
setup with the stock quorum rule. -/
theorem meetsObligations_growing [S.Stock] : ShapeObligations (goldilocks S) (K S A) :=
  meetsObligations_of_local _ _
    (fun V _ _ E rho hn hv =>
      let ⟨_, C, hC, h⟩ := localSuppliers S A rho hn hv
      ⟨_, _, _, _, _, _, _, _, h, goldilocks_fixedSetSuppliers S A rho hn hv C hC⟩)
    (meetsObligations_admissible S A) (by simp [OutputSchema.Serves, schema])
    (meetsObligations_progressFits S A) (meetsObligations_progressTolerant S A)
    (fun _ _ _ r hv => Simulation.guardIdle S r.2 hv)
    (by norm_num [CommitteeHalfFit, Params.standard])

end Consensus.Goldilocks.Obligations.Growing

end
