module
public import ConsensusLean.Milestones.TimelyLeaders
public import ConsensusLean.Spec.Problem.Basic
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Times and slots of the final window

Where the final window fits after a healed start. Arithmetic only. -/

/-! ## Two-query placement of the seed and the final window

Pure time and slot arithmetic on the results of `LedInTime`. Query 1 at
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

/-- **Query 1 fits when query 2 fits.** Under `(P)`, a window read from `t₁` ends by the end of the
window read from `q`. -/
private theorem query_one_fit (G : TimeGrid) (X : ℕ+) (L : Nat) {δt : Nat} {t₁ q : Time}
    (hP : t₁ + (((X : Nat) + δt : Nat) : Time) * G.slotLen ≤ q + G.slotLen) :
    t₁ + (((X : Nat) + L : Nat) : Time) * G.slotLen ≤
      q + (((X : Nat) + L : Nat) : Time) * G.slotLen := by
  have hL := G.slotLen_pos
  have hg : (1 : Time) ≤ ((X : Nat) : Time) := by exact_mod_cast X.pos
  push_cast at hP ⊢
  linarith [mul_le_mul_of_nonneg_right hg hL.le, mul_nonneg (Int.natCast_nonneg δt) hL.le]

/-- **Two-query placement.** Query 1 at `t₁ = max(max start 0, slotTime(u_min) − 1)` gives a seed
slot `u ≥ u_min`, `0 < u`, strictly after `t₁` (`t₁ < slotTime u`), with its duty; query 2 at
`q ≥ max start 0` gives the window start `s₀` with its leaders in time. Under `(P)`, `u + δt ≤ s₀`;
the window ends by `q + (X + L)·slotLen`. Only the fit of query 2 is assumed (`query_one_fit`). -/
theorem two_query_placement {p : EnvPoint V} {key : Fin (Fintype.card V) ≃ V}
    {sel : Slot → Finset (Fin (Fintype.card V))} {G : TimeGrid} {c δt L : Nat} {X : ℕ+}
    {hold : Nat} {dur start stop : Time}
    (hled : LedInTime p key sel G c δt L X hold dur start stop) {u_min : Nat} {q : Time}
    (hP : max (max start 0) (G.slotTime u_min - 1) +
      (((X : Nat) + δt : Nat) : Time) * G.slotLen ≤ q + G.slotLen)
    (hq : max start 0 ≤ q) (hstop : q + (((X : Nat) + L : Nat) : Time) * G.slotLen ≤ stop)
    (hhor : q + (((X : Nat) + L : Nat) : Time) * G.slotLen ≤ p.horizon) :
    ∃ u s₀ : Slot, u_min ≤ u ∧ 0 < u ∧ u + δt ≤ s₀ ∧
      max (max start 0) (G.slotTime u_min - 1) < G.slotTime u ∧
      HonestReadyIn p key sel u dur (G.slotTime u) ((hold : Time) * p.env.ΔAC) ∧
      q < G.slotTime s₀ ∧
      G.slotTime (s₀ + L) ≤ q + (((X : Nat) + L : Nat) : Time) * G.slotLen ∧
      TimelyLeaders {j | (j ≤ L ∧ j + 1 ≠ L) ∧ HonestReadyIn p key sel (s₀ + j) dur
        (G.slotTime (s₀ + j)) ((hold : Time) * p.env.ΔAC)} c δt := by
  set t₁ := max (max start 0) (G.slotTime u_min - 1) with ht₁
  have hL := G.slotLen_pos
  have hfit := query_one_fit G X L hP
  obtain ⟨u, hu1, hu2, hdu, -⟩ := hled t₁ (le_max_left _ _) (hfit.trans hstop) (hfit.trans hhor)
  obtain ⟨s₀, hs1, hs2, hds⟩ := hled q hq hstop hhor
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
  have hspan : G.slotTime (s₀ + L) ≤ q + (((X : Nat) + L : Nat) : Time) * G.slotLen := by
    unfold TimeGrid.slotTime at hs2 ⊢
    push_cast at hs2 ⊢
    linarith
  exact ⟨u, s₀, hmin, hpos, hsep, hu1, hdu.2, hs1, hspan, hds⟩

end Consensus.ProtocolBlocks

end
