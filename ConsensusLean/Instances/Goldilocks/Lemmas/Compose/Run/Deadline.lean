module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model

public section

/-! # Deadlines after restarts, over any node run trace

The relay deadline `max(τ, w_y) + Δ'` depends only on the latest restart through the observation
cut. These facts apply to any `NodeAC` and require no assumptions about honest nodes. -/

namespace Consensus.Goldilocks.RunTrace

variable {P : Params} {A : NodeAC P} {tr : RunTrace A}

/-- With monotone cut times, the latest wake bounds every restart through the cut. -/
theorem time_le_lastWake (hmono : Monotone tr.time) {y : Fin P.n} {k c : Nat}
    (hk : k ≤ c) (hr : tr.RestartAt y k) : (tr.time k : WithBot Time) ≤ tr.lastWake y c := by
  induction c, hk using Nat.le_induction with
  | base => cases k <;> simp [lastWake, hr]
  | succ c hc ih =>
    by_cases hw : tr.RestartAt y (c + 1)
    · simp only [lastWake, hw, ite_true]
      exact WithBot.coe_le_coe.mpr (hmono (Nat.le_succ_of_le hc))
    · simpa only [lastWake, hw, ite_false] using ih

variable (tr)

end Consensus.Goldilocks.RunTrace

namespace Consensus.Goldilocks.Compose

variable {P : Params} {A : NodeAC P} {tr : RunTrace A}

end Consensus.Goldilocks.Compose
