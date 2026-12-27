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
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut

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

/-- The contract's slow delay is `4·fgSlots − 6`. -/
theorem _root_.Consensus.Goldilocks.HealthyAssumptions.fgDelay_val {S : Setup}
    (A : HealthyAssumptions S) : (A.fgDelay : Nat) = 4 * A.fgSlots - 6 := by rfl

theorem healthyCatchUp_val (S : Setup) (A : HealthyAssumptions S) :
    (healthyCatchUp S A : Nat) = 19 := by rfl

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

theorem healthyLatency_final (S : Setup) (A : HealthyAssumptions S) (X : ℕ+) :
    healthyLatency S A .final X = 4 * ((X : Nat) + A.span) + 1 := by rfl

/-- For `Δ ≥ 1`, `19Δ` covers `18Δ + 1`, including safety's literal `+1`. -/
theorem healthyCatchUp_ge_sleepy (S : Setup) (A : HealthyAssumptions S) :
    19 ≤ (healthyCatchUp S A : Nat) := by
  rw [healthyCatchUp_val]

theorem healthyContract_params_eq {S : Setup} (A : HealthyAssumptions S)
    (C : ContractCoefficients) :
    (healthyContract A C).params =
      { Params.standard C.catchUp (4 * S.k + 6)
        (4 * S.k - 5) (fun cap X => C.heal cap X.1) (fun cap X => C.latency cap X.1) with
        η := 12 * S.k + 7, recovery := 9,
        slowDelay := A.fgDelay, ahead := 5, committeeAhead := 5 } := by rfl

theorem healthyCoefficients_catchUp (S : Setup) (A : HealthyAssumptions S) :
    (healthyCoefficients S A).catchUp = healthyCatchUp S A := by rfl

theorem healthyCoefficients_heal (S : Setup) (A : HealthyAssumptions S) :
    (healthyCoefficients S A).heal = healthyHeal S A := by rfl

theorem healthyCoefficients_latency (S : Setup) (A : HealthyAssumptions S) :
    (healthyCoefficients S A).latency = healthyLatency S A := by rfl

noncomputable abbrev K (S : Setup) (A : HealthyAssumptions S) :=
  healthyContract A (healthyCoefficients S A)

/-- **The final progress premise**: from readiness on the run is led in time, for windows as long as
the final pattern of `A`. It does not name the slots, so the pattern itself is not needed. -/
abbrev FinalLed (S : Setup) (A : HealthyAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (run : (Sys (goldilocks S) V).Run) (index : (K S A).Idx) (gst : Time) : Prop :=
  LedInTime run.2.point run.2.key (fun s => run.2.sel (.proposer s))
    (goldilocks S (Model.pubOf run.1)).skel.grid A.finalSlots S.δt A.span index.1 1
    ((Sys (goldilocks S) V).cDur (K S A) run) ((Sys (goldilocks S) V).ready (K S A) gst run)
    run.2.horizon

/-- The recurrence of the final pattern of `A` leads the run in time. -/
theorem finalLed_of_prog {S : Setup} {A : HealthyAssumptions S} {V : Type} [Fintype V]
    [DecidableEq V] {run : (Sys (goldilocks S) V).Run} {index : (K S A).Idx} {gst : Time}
    (hprog : (Sys (goldilocks S) V).prog (shapeProgress (goldilocks S) V) (K S A) .final index
      ((Sys (goldilocks S) V).ready (K S A) gst run) run.2.horizon run) :
    FinalLed S A V run index gst := by
  have h : PatternRecurrence run.2.point run.2.key (fun s => run.2.sel (.proposer s))
      (goldilocks S (Model.pubOf run.1)).skel.grid ⟨A.leaders, index.1, 1⟩
      ((Sys (goldilocks S) V).cDur (K S A) run) ((Sys (goldilocks S) V).ready (K S A) gst run)
      run.2.horizon := hprog
  have h' := h.ledInTime (c := A.finalSlots) (δ := S.δt) (by
    change ProtocolBlocks.TimelyLeaders {j | j ∈ A.leaders.offsets ∧ j + 1 ≠ A.leaders.span} _ _
    rw [A.span_eq]
    exact A.timely)
  change LedInTime _ _ _ _ _ _ A.leaders.span _ _ _ _ _ at h'
  rwa [A.span_eq] at h'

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

/-- The readiness duration of an obligations contract with catch-up `≥ 19` covers `18Δ + 1`, for
any coefficient record `C`, so that it also serves the witnesses over `healthyContract A C`.
At `K S A` the premise is `healthyCatchUp_ge_sleepy`. -/
private theorem cDur_ge_of_catchUp {S : Setup} (A : HealthyAssumptions S) (V : Type) [Fintype V]
    [DecidableEq V] (C : ContractCoefficients) (hC : 19 ≤ (C.catchUp : Nat))
    (r : (Sys (goldilocks S) V).Run) :
    18 * r.1.ΔAC + 1 ≤
      (Sys (goldilocks S) V).cDur (healthyContract A C) r := by
  have hd : (1 : Time) ≤ r.1.ΔAC := r.1.ΔAC_pos
  have hc : (19 : Time) ≤ (C.catchUp : Nat) := by exact_mod_cast hC
  change 18 * r.1.ΔAC + 1 ≤ ((C.catchUp : Nat) : Time) * r.1.ΔAC
  linarith [mul_le_mul_of_nonneg_right hc (zero_le_one.trans hd)]

/-- **The snapshot fit at readiness** for any coefficient record with catch-up `≥ 19`: `c_z + Δp + 1
≤ max ready 0 + 4Δp`, the `lo` condition of the snapshot call at the frame base `max ready 0 + 4Δp`.
Generic in `C` as `cDur_ge_of_catchUp`; its instance at `K S A` is `C := healthyCoefficients S A`,
`hC := healthyCatchUp_ge_sleepy S A`. -/
theorem cutZ_fit_of_catchUp {S : Setup} (A : HealthyAssumptions S) (V : Type) [Fintype V]
    [DecidableEq V] (C : ContractCoefficients) (hC : 19 ≤ (C.catchUp : Nat))
    (r : (Sys (goldilocks S) V).Run) (hn : 1 ≤ Fintype.card V) (g : Time) :
    Healing.cutZ
        (S.params (Model.pubOf r.1) hn).toParams g +
        (S.params (Model.pubOf r.1) hn).Δ + 1 ≤
      max ((Sys (goldilocks S) V).ready (healthyContract A C) g r) 0 +
        4 * (S.params (Model.pubOf r.1) hn).Δ := by
  have h := cDur_ge_of_catchUp A V C hC r
  have hΔ :
      (S.params
        (Model.pubOf r.1) hn).Δ = r.1.ΔAC := rfl
  exact ProtocolBlocks.cutZ_add_lt_ready_add _ g _ (by have := r.1.ΔAC_pos; rw [hΔ]; linarith)

end Consensus.Goldilocks.Obligations
end
