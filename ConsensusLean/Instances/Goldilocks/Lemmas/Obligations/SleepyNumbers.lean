module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.Lemmas.Model.OneRun
public import ConsensusLean.Milestones.Shape.ProgressFit

public section

/-! # The numbers that the sleepy guarantees use

The sleepy and outage proofs read a contract only through these numbers. They are closed formulas in
the lock window `k` and the outer gap, so no timing assumption is needed to state them. The contract
`K S A` of an assumption set `A` has them. -/

namespace Consensus.Goldilocks.Obligations
open AsChainShape Shape Blocks

/-- The contract `L` has the sleepy numbers of the setup `S`: the fixed coefficients, and for the
available and the stable output one ready proposer in every window of a gap `X`, with latency
`4X + 6`. -/
structure SleepyNumbers (S : Setup) (L : Contract ProgressReq) : Prop where
  θ : L.params.θ = 1 / 2
  /-- The readiness covers the catch-up of the proofs, `12Δ − 1`. -/
  catchUp : 12 ≤ L.params.catchUp
  ahead : L.params.ahead = 5
  committeeAhead : L.params.committeeAhead = 5
  /-- The look-back covers the outage window, which is `8k + 6` delays long. -/
  η : 8 * S.k + 6 ≤ L.params.η
  lag : L.params.lag = 4 * S.k + 6
  budget : L.params.budget = 4 * S.k - 5
  recovery : L.params.recovery = 9
  progress : ∀ cap idx, (cap = .available ∨ cap = .stable) → ∃ X : ℕ+,
    L.progress cap idx = .recur ⟨Pattern.single, X, 1⟩ ∧ L.params.latency cap idx = 4 * X + 6

theorem sleepyNumbers (S : Setup) (A : HealthyAssumptions S) : SleepyNumbers S (K S A) where
  θ := rfl
  catchUp := Nat.le_of_ble_eq_true rfl
  ahead := rfl
  committeeAhead := rfl
  η := le_rfl
  lag := rfl
  budget := rfl
  recovery := rfl
  progress := by rintro _ idx (rfl | rfl) <;> exact ⟨idx.1, rfl, rfl⟩

theorem sleepyNumbers_every (S : Setup) :
    SleepyNumbers S (goldilocksSleepyAdvert S).contract where
  θ := rfl
  catchUp := Nat.le_of_ble_eq_true rfl
  ahead := rfl
  committeeAhead := rfl
  η := le_rfl
  lag := rfl
  budget := rfl
  recovery := rfl
  progress := fun _ X _ => ⟨X, rfl, rfl⟩

/-- The advertised numbers of the sleepy guarantees are admissible. -/
theorem sleepyAdvert_admissible (S : Setup) : (goldilocksSleepyAdvert S).params.Admissible where
  catchUp_pos := Nat.succ_pos _
  θ_range := show (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) < 1 by norm_num
  β_range := show (0 : ℚ) < 1 / 3 ∧ (0 : ℚ) < 1 / 2 by norm_num
  α_range := show (1 / 3 : ℚ) ≤ 1 / 3 ∧ (1 / 3 : ℚ) ≤ 1 by norm_num
  budget_pos := by
    have := S.two_le_k
    change 1 ≤ 4 * S.k - 5
    omega

/-- Their fractions are the optimal ones, so five validators are enough. -/
theorem sleepyAdvert_room (S : Setup) {n : Nat} :
    (goldilocksSleepyAdvert S).params.Room n ↔ 5 ≤ n :=
  Params.OptimalFaultTolerance.room_iff ⟨rfl, rfl, rfl⟩ n

theorem sleepyAdvert_fits (S : Setup) :
    ProgressFits (goldilocksSleepyAdvert S).contract (goldilocks S) := fun _ _ _ _ => rfl

theorem sleepyAdvert_tolerant (S : Setup) :
    ProgressTolerant schema (goldilocksSleepyAdvert S).contract := fun _ _ _ =>
  ⟨(2 : ℕ+), show 0 + 2 ≤ 2 from le_rfl⟩

/-- The readiness of a contract with the sleepy numbers covers the node's catch-up. -/
theorem SleepyNumbers.catchUp_le {S : Setup} {L : Contract ProgressReq} (h : SleepyNumbers S L)
    {V : Type} [Fintype V] [DecidableEq V] (run : (Sys (goldilocks S) V).Run)
    (hn : 1 ≤ Fintype.card V) :
    Regimes.catchUp (S.params (Model.pubOf run.1) hn) ≤ (Sys (goldilocks S) V).cDur L run := by
  change 12 * run.1.ΔAC - 1 ≤ (L.params.catchUp : Time) * run.1.ΔAC
  exact (sub_one_lt _).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h.catchUp) run.1.ΔAC_pos.le)

end Consensus.Goldilocks.Obligations

end
