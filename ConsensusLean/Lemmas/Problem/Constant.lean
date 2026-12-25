module
public import ConsensusLean.Milestones.System
public import ConsensusLean.Spec.Problem.Regimes
public import ConsensusLean.Spec.Problem.Activity

public section

/-! # Constant-fault environment points

Static fixtures and reductions of the growing-fault participation vocabulary. -/

namespace Consensus.EnvPoint

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Retaining a constant-fault point does not change it. -/
theorem retain_eq {p : EnvPoint V} (h : p.ConstantFaults) (d : Time) : p.retain d = p := by
  cases p
  simp only [retain, EnvPoint.mk.injEq, true_and, and_true]
  funext t
  exact (h d).trans (h t).symm

omit [Fintype V] [DecidableEq V] in
/-- Honesty is independent of time for a constant fault profile. -/
theorem honestAt_iff_zero {p : EnvPoint V} (h : p.ConstantFaults) (v : V) (t : Time) :
    p.HonestAt v t ↔ p.HonestAt v 0 := by
  simp only [HonestAt, h t]

omit [DecidableEq V] in
/-- Under constant faults, every look-ahead has the original pointwise sleepy meaning. -/
theorem sleepyOn_iff {p : EnvPoint V} (h : p.ConstantFaults) (θ : ℚ) (c W a b : Time) :
    p.SleepyOn θ c W a b ↔ ∀ t, a ≤ t → t ≤ b → p.ReadyAbove θ c t := by
  simp only [SleepyOn, retain_eq h]

end Consensus.EnvPoint

end
