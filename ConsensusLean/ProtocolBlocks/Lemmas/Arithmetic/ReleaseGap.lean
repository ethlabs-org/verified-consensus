module
public import ConsensusLean.Spec.Problem.Basic
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Release-gap arithmetic

Arithmetic of the late-release contract over explicit natural parameters: the FG delay in slots
`f` (`fgSlots`), the release gap `R` and the signing gap `G`. The FG delay bound is `F = 4f − 6`,
and the final gap is `c′ = ⌈(6 + F + R + G)/4⌉` (`releaseFinalSlots`):

* `releaseFinalSlots_budget`: `6 + F + R + G ≤ 4c′`, the final gap pays the FG delay, the release
  wait and the signing wait;
* `release_final_delivery`: the final budget in time, for a run-level FG delay
  `ΔF + R·Δ` whose protocol part satisfies `ΔF ≤ F·Δ`.

No lemma reads a setup or an assumption set. -/

namespace Consensus.ProtocolBlocks

/-- The final gap with a release gap, `c′ = ⌈(6 + (4f − 6) + R + G)/4⌉`, over the FG delay in
slots `f`, the release gap `R` and the signing gap `G`. -/
def releaseFinalSlots (f R G : Nat) : Nat := (6 + (4 * f - 6) + R + G + 3) / 4

theorem releaseFinalSlots_eq (f R G : Nat) :
    releaseFinalSlots f R G = (6 + (4 * f - 6) + R + G + 3) / 4 := by rfl

/-- The final gap pays the FG delay bound, the release wait and the signing wait:
`6 + F + R + G ≤ 4c′`. -/
theorem releaseFinalSlots_budget (f R G : Nat) :
    6 + (4 * f - 6) + R + G ≤ 4 * releaseFinalSlots f R G := by
  rw [releaseFinalSlots_eq]
  omega

/-- **The final gap's delivery at the run-level FG delay `ΔF + R·Δ`**: from the protocol bound
`ΔF ≤ F·Δ`, `6Δ + G·Δ + (ΔF + R·Δ) ≤ 4Δ·c′`. -/
theorem release_final_delivery {f R G : Nat} {Δ ΔF : Time} (hΔ : 0 < Δ)
    (hd : ΔF ≤ ((4 * f - 6 : Nat) : Time) * Δ) :
    6 * Δ + (G : Time) * Δ + (ΔF + (R : Time) * Δ) ≤
      4 * Δ * (releaseFinalSlots f R G : Time) := by
  have hc : (6 + (4 * f - 6 : Nat) + R + G : Time) ≤ 4 * (releaseFinalSlots f R G : Time) := by
    exact_mod_cast releaseFinalSlots_budget f R G
  nlinarith [mul_le_mul_of_nonneg_left hc hΔ.le]

end Consensus.ProtocolBlocks
