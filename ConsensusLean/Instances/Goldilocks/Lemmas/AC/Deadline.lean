module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Trace

public section

/-! # The restart behind an AC delivery deadline -/

namespace Consensus.Goldilocks.ACTrace

variable {P : Params} {FGP : Type} {A : ACInterface P FGP} {tr : ACTrace A}

/-- A finite latest wake is the time of a restart through the observation cut. -/
theorem lastWake_eq_coe {y : Fin P.n} {w : Time} {c : Nat}
    (h : tr.lastWake y c = (w : WithBot Time)) : ∃ k ≤ c, tr.RestartAt y k ∧ tr.time k = w := by
  induction c with
  | zero =>
    unfold lastWake at h
    split_ifs at h with hr
    · exact ⟨0, le_rfl, hr, WithBot.coe_injective h⟩
    · simp at h
  | succ c ih =>
    unfold lastWake at h
    split_ifs at h with hr
    · exact ⟨_, le_rfl, hr, WithBot.coe_injective h⟩
    · obtain ⟨k, hk, h'⟩ := ih h
      exact ⟨k, hk.trans (Nat.le_succ c), h'⟩

/-- With every restart up to cut `c` at or before `τ`, the deadline of `τ` is `τ + Δ`. -/
theorem deadline_eq {y : Fin P.n} {c : Nat} {τ : Time}
    (h : ∀ k ≤ c, tr.RestartAt y k → tr.time k ≤ τ) : tr.deadline y c τ = τ + P.Δ := by
  unfold deadline
  rcases hw : tr.lastWake y c with _ | w
  · rfl
  · obtain ⟨k, hk, hrk, rfl⟩ := lastWake_eq_coe hw
    simp [Option.elim, max_eq_left (h k hk hrk)]

end Consensus.Goldilocks.ACTrace
