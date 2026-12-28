module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyAssumptions

public section

/-! # Goldilocks Obligations: the named coefficients of the nonfinal reset envelope

Characterising lemmas of parameter-only coefficients, functions of the setup `S` and the index `X`
alone, shared by the reset envelope (`Growing/Obligations/Healthy/PreparationReset`) and the heal
coefficient, all fixed before any run, GST or reset is chosen. `healthyDrainLen` and `healthyMargin`
are defined in the statement module `Statements/Correct` (the heal coefficient reads them);
the envelope's `healthyResetCoeff` and `healthyResetSlack`, which no statement reads, are defined
here.

* `healthyDrainLen S X = 2k + X`: the drain length `L_drain` of the heal margin.
* `healthyResetCoeff S X = 16k + 16X + 16(δ_t + X) + 40`: `R`, with the envelope
  `a ≤ ready + R·Δ + r + 4GΔ` for the nonfinal route, where `G = A.signGap` and `a` is the start of
  the floors, up to `k` slots before the reset (`ResetWithin`). The reset itself comes by
  `ready + (R + 4k)Δ + r + 4GΔ`. This covers `(4k + 16(k + X) + 16(δ_t + X − 1) + 52)Δ + 4GΔ` of
  `Generic.exists_reset_within`, started `k` slots after `ready`, where every one of the four
  stretches warms up for `k` slots, with the same signing reserve on both sides. The final route
  uses `(R + 4k)Δ + 5(d + GΔ)` to cover `(4k + 16(k + X) + 16(δ_t + X − 1) + 52)Δ + 4(d + GΔ)`,
  where `d` is the raw vote latency.
* `healthyResetSlack S X = 0`: `r`.
* `healthyMargin S A X = 16 L_drain + 8k + 28δ_t + 28X + 56 + 5G`: the heal margin, `G = A.signGap`,
  `healthyHeal = catchUp + M_f`, the final route's heal-bound margin on the key-dependent
  rise-round route at `λ = 2Δ` (the test `Obligations.Test.Contract.heal_val`). It covers
  the nonfinal reset reserve `R + 8k + 4X + 29 + r` when `δ_t ≥ 6` (`healthyMargin_ge_reset`, slack
  `16k + 12δ_t + 8X − 13 + 5G`). -/

namespace Consensus.Goldilocks.Obligations
open AsChainShape

/-- The reset coefficient `R = 16k + 16X + 16(δ_t + X) + 40` of the nonfinal reset envelope
(rise-round route). -/
def healthyResetCoeff (S : Setup) (X : ℕ+) : Nat := 16 * S.k + 16 * X + 16 * (S.δt + X) + 40

/-- The literal slack `0` of the nonfinal reset envelope (not an FG delay bound). -/
def healthyResetSlack (_S : Setup) (_X : ℕ+) : Nat := 0

theorem healthyDrainLen_val (S : Setup) (X : ℕ+) : healthyDrainLen S X = 2 * S.k + X := by rfl

theorem healthyResetCoeff_val (S : Setup) (X : ℕ+) :
    healthyResetCoeff S X = 16 * S.k + 16 * X + 16 * (S.δt + X) + 40 := by rfl

theorem healthyResetSlack_val (S : Setup) (X : ℕ+) : healthyResetSlack S X = 0 := by rfl

theorem healthyMargin_val (S : Setup) (A : HealthyAssumptions S) (X : ℕ+) :
    healthyMargin S A X =
      16 * healthyDrainLen S X + 8 * S.k + 28 * S.δt + 28 * X + 56 + 5 * A.signGap := by rfl

/-- What the proofs need of the heal margin: `24k + 20δ_t + 36X + 56 + 5G`. The final route needs
all of it (`final_reset_bounds_within`). -/
theorem healthyMargin_ge (S : Setup) (A : HealthyAssumptions S) (X : ℕ+) :
    24 * S.k + 20 * S.δt + 36 * (X : Nat) + 56 + 5 * A.signGap ≤ healthyMargin S A X := by
  rw [healthyMargin_val, healthyDrainLen_val]
  omega

/-- `M_f` covers the nonfinal reset reserve `R + 8k + 4X + 29` when `δ_t ≥ 6` (slack
`16k + 12δ_t + 8X − 13 + 5G`, where `G = A.signGap`), also when both sides pay `5L` for vote
latency. -/
private theorem healthyMargin_ge_reset_within (S : Setup) (A : HealthyAssumptions S) (X : ℕ+)
    (hδ : 6 ≤ S.δt) (L : Nat) :
    healthyResetCoeff S X + 8 * S.k + 4 * (X : Nat) + 29 + 5 * L ≤ healthyMargin S A X + 5 * L := by
  have := healthyMargin_ge S A X
  rw [healthyResetCoeff_val]
  omega

/-- The same-tick nonfinal reset reserve. -/
theorem healthyMargin_ge_reset (S : Setup) (A : HealthyAssumptions S) (X : ℕ+) (hδ : 6 ≤ S.δt) :
    healthyResetCoeff S X + 8 * S.k + 4 * (X : Nat) + 29 ≤ healthyMargin S A X := by
  simpa only [mul_zero, add_zero] using healthyMargin_ge_reset_within S A X hδ 0

end Consensus.Goldilocks.Obligations

end
