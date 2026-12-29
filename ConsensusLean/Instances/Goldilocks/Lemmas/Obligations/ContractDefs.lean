module
public import ConsensusLean.Instances.Goldilocks.Milestones.Contract
public import ConsensusLean.Instances.Goldilocks.Milestones.AsChainShape
public import ConsensusLean.Milestones.Shape.Obligations
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
public import ConsensusLean.Lemmas.Problem.Facts.Regimes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyAssumptions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ResetCoefficients
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap

public section

/-! # Goldilocks Obligations: the obligations contract and its coefficients

The characterising lemmas of the coefficients under `HealthyAssumptions` (`healthyCatchUp`,
`healthyHeal`, `healthyLatency`) and of the contract `healthyContract`, all defined in
`HealthyAssumptions`, and the abbreviation `K`. At an assumption set they are the coefficients of
`Statements/Correct` (`healthyContract_healthy`). The attestation delay of a healthy run is
`slowDur` (HSSharedRun). -/

namespace Consensus.Goldilocks.Obligations
open AsChainShape
open Blocks Shape

theorem healthyHeal_val (S : Setup) (A : HealthyAssumptions S) (cap : Capability) (X : ℕ+) :
    healthyHeal S A cap X = (healthyCatchUp S A : Nat) + healthyMargin S A X := by rfl

/-- **The coefficient inequality (★)** of the nonfinal reset envelope, at every capability: the
heal budget of `healthy_preparation_reset_fit_at` (`Growing/Obligations/Healthy/PreparationReset`)
at the named `R = healthyResetCoeff` and `r = healthyResetSlack`. -/
theorem healthyHeal_ge_reset (S : Setup) (A : HealthyAssumptions S) (cap : Capability)
    (X : ℕ+) :
    (healthyCatchUp S A : Nat) + (healthyResetCoeff S X + 8 * S.k + 4 * (X : Nat) + 26) +
      healthyResetSlack S X + 3 ≤ healthyHeal S A cap X := by
  rw [healthyHeal_val, healthyResetSlack_val]
  have := healthyMargin_ge_reset S A X A.six_le_δt
  omega

theorem healthyContract_params_eq {S : Setup} (A : HealthyAssumptions S)
    (C : ContractCoefficients) :
    (healthyContract A C).params =
      { Params.standard C.catchUp (4 * S.k + 6)
        (4 * S.k - 5) (fun cap X => C.heal cap X.1) (fun cap X => C.latency cap X.1) with
        η := 8 * S.k + 6, recovery := 9,
        slowDelay := A.fgDelay, ahead := 5, committeeAhead := 5 } := by rfl

theorem healthyCoefficients_catchUp (S : Setup) (A : HealthyAssumptions S) :
    (healthyCoefficients S A).catchUp = healthyCatchUp S A := by rfl

theorem healthyCoefficients_heal (S : Setup) (A : HealthyAssumptions S) :
    (healthyCoefficients S A).heal = healthyHeal S A := by rfl

noncomputable abbrev K (S : Setup) (A : HealthyAssumptions S) :=
  healthyContract A (healthyCoefficients S A)

/-- Every vote binding selects one proposer per slot, so every recurrence fits. -/
theorem meetsObligations_progressFits (S : Setup) (A : HealthyAssumptions S) :
    ProgressFits (K S A) (goldilocks S) := by
  intro cap i pub s
  rfl

/-- At an outer gap beyond the local span there is room for a bad slot. -/
theorem meetsObligations_progressTolerant (S : Setup) (A : HealthyAssumptions S) :
    ProgressTolerant schema (K S A) := by
  intro cap _ N
  let P := if cap = .final then A.leaders else Pattern.single
  refine ⟨⟨⟨P.span + 2, by omega⟩, A.admits_final.mono ?_⟩, Nat.le_refl _⟩
  change P.span + 2 ≤ A.span + 2
  by_cases hc : cap = .final
  · simp only [P, hc, ite_true, A.span_eq, le_refl]
  · simp only [P, hc, ite_false]
    change 0 + 2 ≤ _
    omega

/-- Fixed thresholds and positive finite catch-up/budget are admissible. -/
theorem meetsObligations_admissible (S : Setup) (A : HealthyAssumptions S) :
    (K S A).params.Admissible := by
  rw [healthyContract_params_eq]
  exact {
    catchUp_pos := (healthyCoefficients S A).catchUp.pos
    θ_range := by norm_num [Params.standard]
    β_range := by norm_num [Params.standard]
    α_range := by norm_num [Params.standard]
    budget_pos := by have := S.two_le_k; dsimp [Params.standard]; omega }

/-- The stock contract retains the optimal fault-tolerance fractions. -/
theorem meetsObligations_optimalFaultTolerance (S : Setup) (A : HealthyAssumptions S) :
    (K S A).params.OptimalFaultTolerance := by
  rw [healthyContract_params_eq]
  constructor <;> norm_num [Params.standard]

end Consensus.Goldilocks.Obligations
end
