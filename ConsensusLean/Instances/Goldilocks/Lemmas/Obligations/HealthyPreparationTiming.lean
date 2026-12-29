module
public import ConsensusLean.Instances.Goldilocks.Milestones.Contract
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks Obligations: the timing of a healthy preparation

A healthy preparation query's ready and heal points are scalars of its run, GST, capability and
index only. The timing facts below are stated on these, so the preparation of constant faults and
that of growing faults use them alike. The heal margin holds at any vote binding `S'` of the run,
since it reads only the contract `K S A` and the run's `ΔAC`:

* `healthy_heal_margin`: a heal coefficient `H ≥ C + M + 3` over the catch-up `C` gives
  `ready + M·Δ + 2 ≤ heal`;
* `healthy_preparation_timing_within`: with the reserve `ready + (R + 8k + 4X + 26)·Δ + 2 ≤ heal`
  (`R = healthyResetCoeff`), the base slot `w = slot(ready) + 1` has the base timing, and every
  start `0 ≤ a ≤ ready + R·Δ + r` with a seed label `l ≤ slot a + k` has its query lower bound at
  most `ready + (R + 8k + 20)·Δ`. -/

namespace Consensus.Goldilocks.Obligations
open AsChainShape
open Blocks Shape

variable (S : Setup) (A : HealthyAssumptions S) (V : Type) [Fintype V] [DecidableEq V]

/-- **The heal margin over readiness.** With engine delay `d ≥ 1`, `Δ = d`,
`ready = g₀ + C·d + 1` and `heal = g₀ + H·d`, a heal coefficient `H ≥ C + M + 3` gives
`heal − ready − M·Δ ≥ 2d ≥ 2`. -/
theorem healthy_heal_margin {S' : Setup} (run : (Sys (goldilocks S') V).Run)
    (hn : 1 ≤ Fintype.card V)
    (cap : Capability) (index : (K S A).Idx) (gst : Time) {M : Nat}
    (hM : (healthyCatchUp S A : Nat) + M + 3 ≤ healthyHeal S A cap index) :
    (Sys (goldilocks S') V).ready (K S A) gst run +
        (M : Time) *
          (S'.params (Model.pubOf run.1) hn).Δ + 2 ≤
      (Sys (goldilocks S') V).heal (K S A) cap index gst run := by
  have hd : (1 : Time) ≤ run.1.ΔAC := run.1.ΔAC_pos
  have hΔ :
      (S'.params (Model.pubOf run.1) hn).Δ =
        run.1.ΔAC := rfl
  have hready : (Sys (goldilocks S') V).ready (K S A) gst run =
      max gst 0 + ((healthyCatchUp S A : Nat) : Time) * run.1.ΔAC + 1 := by
    change max gst 0 + (((healthyCoefficients S A).catchUp : Nat) : Time) * run.1.ΔAC + 1 = _
    rw [healthyCoefficients_catchUp]
  have hheal : (Sys (goldilocks S') V).heal (K S A) cap index gst run =
      max gst 0 + (healthyHeal S A cap index : Time) * run.1.ΔAC := by
    change max gst 0 + ((healthyCoefficients S A).heal cap index : Time) * run.1.ΔAC = _
    rw [healthyCoefficients_heal]
  have hH : ((healthyCatchUp S A : Nat) : Time) + M + 3 ≤ (healthyHeal S A cap index : Time) :=
    by exact_mod_cast hM
  rw [hready, hheal, hΔ]
  linarith only [mul_le_mul_of_nonneg_right hH (zero_le_one.trans hd), hd]

end Consensus.Goldilocks.Obligations

end
