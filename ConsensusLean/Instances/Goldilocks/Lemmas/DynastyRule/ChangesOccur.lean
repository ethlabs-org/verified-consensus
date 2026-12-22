module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Examples
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.GoldilocksLink
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks with dynasties: changes happen

`goldilocks_changesOccur`: `ChangesOccur` for Goldilocks with dynasties, from the two healthy rows
in `HealthyRows`. The final theorem has to supply these rows as proved, not assume them; their proof
does not use the examples, so nothing is circular.

What the runs in `Examples` need of the node and of the model is proved here for the compiled chain
shape and carried over (`of_compiled_led`). -/

namespace Consensus.Goldilocks.DynastyRule
open Model TableRule AsChainShape Shape

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

private theorem compiled_nodeFacts {K : Advert} (hβ : K.params.β ≤ 1 / 3)
    (rho : Model.Run (compiled (goldilocks (withDynasties S))) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    NodeFacts K (compiledHost (withDynasties S) (pubOf E) hn) rho :=
  (compiled_link rho hn hv hc).nodeFacts hv hβ (dynasty.quorum_rule _ _).symm
    (fun _ _ h => compiled_head rho hn hv hc h) fun _ _ h => compiled_starts rho hn hv h

/-- **Changes happen on Goldilocks with dynasties**: a deposit and an exit take effect, the sleepy
and outage regimes occur with changed tables, and a healthy run goes on although a third of all
validators have turned faulty after they exited. -/
theorem goldilocks_changesOccur (S : Setup) (A : ContractAssumptions (withDynasties S))
    (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V)
    (hr : (goldilocksAdvert A).params.Room (Fintype.card V))
    (rows : ∀ (E : Env V) (rho : Model.Run (goldilocksFamily (withDynasties S)) E),
      rho.ExecutionValid → ¬ rho.HashCollision → ∀ i,
        HealthyRows (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A)
          (goldilocksHost (withDynasties S) (pubOf E) hn) rho i 0) :
    Split.ChangesOccur (goldilocksLeaders (withDynasties S)) (goldilocksAdvert A) dynasty
      (deadline (goldilocksAdvert A)) (goldilocksHost (withDynasties S)) V hn := by
  have ha : (goldilocksAdvert A).params.Admissible :=
    Obligations.meetsObligations_admissible (withDynasties S) A
  have ho : (goldilocksAdvert A).params.OptimalFaultTolerance :=
    Obligations.meetsObligations_optimalFaultTolerance (withDynasties S) A
  have h5 : 5 ≤ Fintype.card V := by
    have h := hr.1
    rw [ho.θ_eq] at h
    have : (4 : ℚ) < Fintype.card V := by linarith
    have : 4 < Fintype.card V := by exact_mod_cast this
    omega
  revert rows
  refine of_compiled_led (withDynasties S) (p := fun F L N => (∀ (E : Env V) (rho : Model.Run F E),
    rho.ExecutionValid → ¬ rho.HashCollision → ∀ i,
      HealthyRows L (goldilocksAdvert A) (N (pubOf E) hn) rho i 0) →
    Split.ChangesOccur L (goldilocksAdvert A) dynasty (deadline (goldilocksAdvert A)) N V hn)
    fun rows => ?_
  exact changesOccur_of hn ha.catchUp_pos ha.budget_pos ho h5 fun E haw hΔ =>
    ⟨fun rho hv hc => compiled_nodeFacts ho.β_eq.le rho hn hv hc, rows E,
      fun m hm => exists_awakeRun (goldilocks (withDynasties S))
        (shapeLeaders_observes (withDynasties S))
        (fun pub s => congrFun (congrFun (shapeLeaders_role (withDynasties S)) pub) s) ho
        (Obligations.meetsObligations_progressFits (withDynasties S) A) haw hΔ hm,
      fun rho hv hcau hrel v i c h hA => compiled_submitted rho hn hv hcau hrel h hA⟩

end Consensus.Goldilocks.DynastyRule
end
