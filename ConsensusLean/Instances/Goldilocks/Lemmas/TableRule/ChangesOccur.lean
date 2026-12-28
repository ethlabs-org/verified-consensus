module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyAssumptions
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Examples
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks: changes happen

`goldilocks_changesOccur`: `ChangesOccur` for Goldilocks with any policy that hands over and
settles, from the two healthy rows in `HealthyRows`. The final theorem has to supply these rows as
proved, not assume them; their proof does not use the examples, so nothing is circular.

What the runs in `Examples` need of the node and of the model (`goldilocks_exampleFacts`) is proved
for the compiled chain shape and carried over (`of_compiled_led`). -/

namespace Consensus.Goldilocks.TableRule
open Model AsChainShape Shape

variable {S : Setup} {M : Mechanism} {r : Nat} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- What the examples use of Goldilocks (`ExampleFacts`). -/
theorem goldilocks_exampleFacts (hS : S.quorum = M.quorum) (hM : M.HandsOver)
    (A : HealthyAssumptions S) (haw : ∀ v t, E.awake v t = true) (hΔ : 1 < E.ΔAC)
    (hn : 1 ≤ (pubOf E).n) (rows : ∀ rho : Model.Run (goldilocksFamily S) E,
      rho.ExecutionValid → ¬ rho.HashCollision → ∀ i, HealthyRows (goldilocksLeaders S)
        (healthyAdvert A) M (goldilocksHost S (pubOf E) hn)
        ((healthyAdvert A).params.latency .final) rho i 0) :
    ExampleFacts (goldilocksLeaders S) (healthyAdvert A) M (goldilocksHost S (pubOf E) hn)
      ((healthyAdvert A).params.latency .final) := by
  have ho : (healthyAdvert A).params.OptimalFaultTolerance :=
    Obligations.meetsObligations_optimalFaultTolerance S A
  revert rows
  exact of_compiled_led S (p := fun F L N => (∀ rho : Model.Run F E, rho.ExecutionValid →
      ¬ rho.HashCollision → ∀ i, HealthyRows L (healthyAdvert A) M (N (pubOf E) hn)
        ((healthyAdvert A).params.latency .final) rho i 0) →
    ExampleFacts L (healthyAdvert A) M (N (pubOf E) hn)
      ((healthyAdvert A).params.latency .final)) fun rows =>
    ⟨fun rho hv hc => (compiled_link rho hn hv hc).nodeFacts hM hv ho.β_eq.le (host_counts hS)
        (fun _ _ h => compiled_head rho hn hv hc h) fun _ _ h => compiled_starts rho hn hv h,
      rows, fun m hm => exists_awakeRun (goldilocks S)
        (fun pub s => congrFun (congrFun (shapeLeaders_role S) pub) s) ho
        (Obligations.meetsObligations_progressFits S A) haw hΔ hm,
      fun rho hv hcau hrel v i c h hA => compiled_submitted rho hn hv hcau hrel h hA⟩

/-- **Changes happen on Goldilocks**: a deposit and an exit take effect, the sleepy
and outage regimes occur with changed tables, and a healthy run goes on although a third of all
validators have turned faulty after they exited. -/
theorem goldilocks_changesOccur (h1 : 1 ≤ r) (S : Setup) (hS : S.quorum = M.quorum)
    (hM : M.HandsOver) (hR : M.Settles r) (A : HealthyAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V)
    (hr : (healthyAdvert A).params.Room (Fintype.card V))
    (rows : ∀ (E : Env V) (rho : Model.Run (goldilocksFamily S) E),
      rho.ExecutionValid → ¬ rho.HashCollision → ∀ i,
        HealthyRows (goldilocksLeaders S) (healthyAdvert A) M
          (goldilocksHost S (pubOf E) hn) ((healthyAdvert A).params.latency .final) rho i 0) :
    Split.ChangesOccur (goldilocksLeaders S) (healthyAdvert A) M
      (settleBy r (healthyAdvert A)) (goldilocksHost S) V hn := by
  have ha : (healthyAdvert A).params.Admissible :=
    Obligations.meetsObligations_admissible S A
  have ho : (healthyAdvert A).params.OptimalFaultTolerance :=
    Obligations.meetsObligations_optimalFaultTolerance S A
  have h5 : 5 ≤ Fintype.card V := by
    have h := hr.1
    rw [ho.θ_eq] at h
    have : (4 : ℚ) < Fintype.card V := by linarith
    have : 4 < Fintype.card V := by exact_mod_cast this
    omega
  exact changesOccur_of h1 hM hR hn ha.catchUp_pos ha.budget_pos ho h5 fun E haw hΔ =>
    goldilocks_exampleFacts hS hM A haw hΔ hn (rows E)

end Consensus.Goldilocks.TableRule
end
