module
public import ConsensusLean.Spec.Blocks.Progress
public import ConsensusLean.Spec.Problem.Basic
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Times and slots of the final window

Where the final window fits after a healed start. Arithmetic only. -/

/-! ## The final heal margin covers a gap window

The coefficient arithmetic of the final route: the heal margin of the final capability pays the
horizon step `B + (12c − 2)Δ` of a gap-`c` window of the reset bound `B`, for every `c` with
`3c ≤ δ_t` (`final_heal_horizon_fit_within`), used by the final query timing (`FinalQueryTiming`).
-/

namespace Consensus.ProtocolBlocks

/-- **The final heal margin covers a window of span `3c`** (symbolic in `c`). With the reset bound
`B = ready + (16 L_drain + 24δ_t + 24X + 40)·Δ` and `M_f = 16 L_drain + 8k + 28δ_t + 28X + 56`, the
horizon step of a gap-`c` window, `B + (12c − 2)·Δ`, stays below `ready + M_f·Δ − 1` for every `c`
with `3c ≤ δ_t`: the slack `M_f − (B − ready)/Δ − 12c + 2 = 8k + 4δ_t + 4X + 18 − 12c ≥ 8k + 4X +
18` is positive. So `contract_heal` needs no change for a gap `c` with `3c ≤ δ_t`. -/
theorem final_heal_horizon_fit_within {D Ld k δt X c latency : Time} {L : Nat}
    (hD : 0 < D) (hk : 0 ≤ k) (hX : 0 ≤ X) (h3c : 3 * c ≤ δt)
    (hlat : latency ≤ (L : Time) * D) :
    (16 * Ld + 24 * δt + 24 * X + 40 + (12 * c - 2)) * D + 1 + 5 * latency ≤
      (16 * Ld + 8 * k + 28 * δt + 28 * X + 56 + 5 * (L : Time)) * D := by
  have h1 : 0 ≤ (4 * δt - 12 * c) * D := mul_nonneg (by linarith only [h3c]) hD.le
  have h2 : 0 ≤ k * D := mul_nonneg hk hD.le
  have h3 : 0 ≤ X * D := mul_nonneg hX hD.le
  have key : (16 * Ld + 8 * k + 28 * δt + 28 * X + 56) * D -
      ((16 * Ld + 24 * δt + 24 * X + 40 + (12 * c - 2)) * D + 1) =
      8 * (k * D) + (4 * δt - 12 * c) * D + 4 * (X * D) + 18 * D - 1 := by ring
  have hD1 : (1 : Time) ≤ D := hD
  calc
    _ ≤ (16 * Ld + 8 * k + 28 * δt + 28 * X + 56) * D + 5 * ((L : Time) * D) := by
      linarith only [key, h1, h2, h3, hD1, hlat]
    _ = _ := by ring

end Consensus.ProtocolBlocks

/-! ## Two-query placement of the seed and the final window

Pure time and slot arithmetic on the results of `PatternRecurrence`. Query 1 at
`t₁ = max(max start 0, slotTime(u_min) − 1)` returns the seed slot `u ≥ u_min`; query 2 at `q`
returns the window start `s₀`. Under the placement condition `(P)`,
`t₁ + (gap + δt)·slotLen ≤ q + slotLen`, the seed is at least `δt` slots before the window:
`u + δt ≤ s₀`. Query 1 fits whenever query 2 fits.

No producer is assumed: the duties are `HonestReadyIn`, not proposals (duty → proposal is the
adapter's step). -/

namespace Consensus.ProtocolBlocks

open Consensus.Blocks

variable {V : Type} [Fintype V]

/-- `slotTime` is order-reflecting. -/
private theorem slot_le_of_slotTime_le (G : TimeGrid) {s s' : Slot}
    (h : G.slotTime s ≤ G.slotTime s') : s ≤ s' := by
  unfold TimeGrid.slotTime at h
  have := G.slotLen_pos
  have h' : (s : Int) ≤ s' := le_of_mul_le_mul_right h this
  exact_mod_cast h'

/-- **Query 1 fits when query 2 fits.** Under `(P)`, a pattern read from `t₁` ends by the end of
the pattern read from `q`. -/
private theorem query_one_fit (G : TimeGrid) (ρ : Recurrence) {δt : Nat} {t₁ q : Time}
    (hP : t₁ + (((ρ.gap : Nat) + δt : Nat) : Time) * G.slotLen ≤ q + G.slotLen) :
    t₁ + (ρ.len : Time) * G.slotLen ≤ q + (ρ.len : Time) * G.slotLen := by
  have hL := G.slotLen_pos
  have hg : (1 : Time) ≤ ((ρ.gap : Nat) : Time) := by exact_mod_cast ρ.gap.pos
  unfold Recurrence.len
  push_cast at hP ⊢
  linarith [mul_le_mul_of_nonneg_right hg hL.le, mul_nonneg (Int.natCast_nonneg δt) hL.le]

/-- **Two-query placement.** Query 1 at `t₁ = max(max start 0, slotTime(u_min) − 1)` gives a seed
slot `u ≥ u_min`, `0 < u`, strictly after `t₁` (`t₁ < slotTime u`), with its offset-0 duty; query 2
at `q ≥ max start 0` gives the window start `s₀` with all its duties. Under `(P)`, `u + δt ≤ s₀`;
the window's pattern ends by `q + len·slotLen`. Only the fit of query 2 is assumed
(`query_one_fit`). -/
theorem two_query_placement {p : EnvPoint V} {key : Fin (Fintype.card V) ≃ V}
    {sel : Slot → Finset (Fin (Fintype.card V))} {G : TimeGrid} {ρ : Recurrence}
    {c start stop : Time} (hrec : PatternRecurrence p key sel G ρ c start stop)
    (h0 : 0 ∈ ρ.pattern.offsets) {u_min δt : Nat} {q : Time}
    (hP : max (max start 0) (G.slotTime u_min - 1) +
      (((ρ.gap : Nat) + δt : Nat) : Time) * G.slotLen ≤ q + G.slotLen)
    (hq : max start 0 ≤ q) (hstop : q + (ρ.len : Time) * G.slotLen ≤ stop)
    (hhor : q + (ρ.len : Time) * G.slotLen ≤ p.horizon) :
    ∃ u s₀ : Slot, u_min ≤ u ∧ 0 < u ∧ u + δt ≤ s₀ ∧
      max (max start 0) (G.slotTime u_min - 1) < G.slotTime u ∧
      G.slotTime u ≤ max (max start 0) (G.slotTime u_min - 1) +
        ((ρ.gap : Nat) : Time) * G.slotLen ∧
      HonestReadyIn p key sel u c (G.slotTime u) ((ρ.hold : Time) * p.env.ΔAC) ∧
      q < G.slotTime s₀ ∧ G.slotTime s₀ ≤ q + ((ρ.gap : Nat) : Time) * G.slotLen ∧
      G.slotTime (s₀ + ρ.pattern.span) ≤ q + (ρ.len : Time) * G.slotLen ∧
      ∀ j ∈ ρ.pattern.offsets, HonestReadyIn p key sel (s₀ + j) c (G.slotTime (s₀ + j))
        ((ρ.hold : Time) * p.env.ΔAC) := by
  set t₁ := max (max start 0) (G.slotTime u_min - 1) with ht₁
  have hL := G.slotLen_pos
  have hfit := query_one_fit G ρ hP
  obtain ⟨u, hu1, hu2, hdu⟩ := hrec t₁ (le_max_left _ _) (hfit.trans hstop) (hfit.trans hhor)
  obtain ⟨s₀, hs1, hs2, hds⟩ := hrec q hq hstop hhor
  have hmin : u_min ≤ u := by
    refine slot_le_of_slotTime_le G ?_
    have : G.slotTime u_min - 1 < G.slotTime u := lt_of_le_of_lt (le_max_right _ _) hu1
    exact Int.le_of_sub_one_lt this
  have hpos : 0 < u := by
    refine Nat.pos_of_ne_zero fun hz => ?_
    subst hz
    have : (0 : Time) ≤ t₁ := (le_max_right start 0).trans (le_max_left _ _)
    simp [TimeGrid.slotTime] at hu1
    linarith
  have hsep : u + δt ≤ s₀ := by
    have hlt : ((u + δt : Nat) : Time) * G.slotLen < (s₀ + 1 : Int) * G.slotLen := by
      unfold TimeGrid.slotTime at hu2 hs1
      push_cast at hP hu2 hs1 ⊢
      linarith
    have h1 := lt_of_mul_lt_mul_right hlt hL.le
    have h2 : u + δt < s₀ + 1 := by exact_mod_cast h1
    exact Nat.lt_succ_iff.mp h2
  have hspan : G.slotTime (s₀ + ρ.pattern.span) ≤ q + (ρ.len : Time) * G.slotLen := by
    unfold TimeGrid.slotTime at hs2 ⊢
    unfold Recurrence.len
    push_cast at hs2 ⊢
    linarith
  exact ⟨u, s₀, hmin, hpos, hsep, hu1, hu2, hdu 0 h0, hs1, hs2, hspan, hds⟩

end Consensus.ProtocolBlocks

end
