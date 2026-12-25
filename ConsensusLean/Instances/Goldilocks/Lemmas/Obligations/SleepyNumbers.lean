module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.Lemmas.Model.OneRun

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
  catchUp : L.params.catchUp = 19
  ahead : L.params.ahead = 5
  committeeAhead : L.params.committeeAhead = 5
  η : L.params.η = 12 * S.k + 7
  lag : L.params.lag = 4 * S.k + 6
  budget : L.params.budget = 4 * S.k - 5
  recovery : L.params.recovery = 9
  progress : ∀ cap idx, (cap = .available ∨ cap = .stable) → ∃ X : ℕ+,
    L.progress cap idx = .recur ⟨Pattern.single, X, 1⟩ ∧ L.params.latency cap idx = 4 * X + 6

theorem sleepyNumbers (S : Setup) (A : ContractAssumptions S) : SleepyNumbers S (K S A) where
  θ := rfl
  catchUp := rfl
  ahead := rfl
  committeeAhead := rfl
  η := rfl
  lag := rfl
  budget := rfl
  recovery := rfl
  progress := by rintro _ idx (rfl | rfl) <;> exact ⟨idx.1, rfl, rfl⟩

theorem sleepyNumbers_every (S : Setup) :
    SleepyNumbers S (goldilocksSleepyAdvert S).contract where
  θ := rfl
  catchUp := rfl
  ahead := rfl
  committeeAhead := rfl
  η := rfl
  lag := rfl
  budget := rfl
  recovery := rfl
  progress := fun _ X _ => ⟨X, rfl, rfl⟩

/-- The readiness of a contract with the sleepy numbers covers the node's catch-up. -/
theorem SleepyNumbers.catchUp_le {S : Setup} {L : Contract ProgressReq} (h : SleepyNumbers S L)
    {V : Type} [Fintype V] [DecidableEq V] (run : (Sys (goldilocks S) V).Run)
    (hn : 1 ≤ Fintype.card V) :
    Regimes.catchUp (S.params (Model.pubOf run.1) hn) ≤ (Sys (goldilocks S) V).cDur L run := by
  have hd : (1 : Time) ≤ run.1.ΔAC := run.1.ΔAC_pos
  change 18 * run.1.ΔAC ≤ (L.params.catchUp : Time) * run.1.ΔAC
  rw [h.catchUp]
  exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hd)

end Consensus.Goldilocks.Obligations

end
