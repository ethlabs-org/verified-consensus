module
public import ConsensusLean.Instances.Goldilocks.Milestones.Contract
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ResetCoefficients
import ConsensusLean.Spec.Problem.Basic
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.FinalWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ProposerGap
import ConsensusLean.Spec.Blocks.Progress
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.FinCases
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap

public section

/-! # Goldilocks Obligations: the scalar timing of a final query

A final query's progress, maturity and horizon bound are premises on its run, GST, query time and
index only. The timing facts below are stated on these, so the final query of constant faults and
that of growing faults use them alike:

* `final_query_duty`: the final premise `FinalLed` (`recurrence_gap` on `LedInTime.single`) gives,
  in every slot window `[x₀, x₀ + X)` inside `[s₀, N]`, a slot `x > 0` with `t_x ≤ horizon` whose
  designated proposer duty is honest and ready;
* `final_reset_bounds_within`: the ready scalar, the snapshot fit, the reset bound
  `B = ready + (16 L_drain + 16δ_t + 16X + 40)·Δ + 5d` between `ready + 4Δ` and the horizon, the
  horizon of every gap window that the reset frame reads (the final latency pays for it), and the
  placement (H3) of every reset `0 ≤ a ≤ B` at `u_min = slot a + 2k + 5`. The coefficient input is
  the final heal margin. -/

namespace Consensus.Goldilocks.Obligations
open AsChainShape Simulation

open Blocks Shape
open AC (gbar)

variable (S : Setup) (A : HealthyAssumptions S) (V : Type) [Fintype V] [DecidableEq V]

/-- The grid of the run's family has the protocol slot times. -/
private theorem grid_slotTime (run : (Sys (goldilocks S) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (s : Nat) :
    (goldilocks S (Model.pubOf run.1)).skel.grid.slotTime s =
      (S.params (Model.pubOf run.1) hn).ts s := by
  change (s : Time) * (4 * run.1.ΔAC) = 4 * run.1.ΔAC * s
  ring

/-- The grid's slot length is `4Δ`. -/
private theorem grid_slotLen (run : (Sys (goldilocks S) V).Run)
    (hn : 1 ≤ Fintype.card V) :
    (goldilocks S (Model.pubOf run.1)).skel.grid.slotLen =
      4 * (S.params (Model.pubOf run.1) hn).Δ := by
  have h1 := grid_slotTime S V run hn 1
  simp only [TimeGrid.slotTime, AC.ACParams.ts] at h1
  push_cast at h1
  linarith only [h1]

/-- **The honest-ready duties of a final query.** For windows of `A.span` slots,
with `max ready 0 + 4Δ ≤ t_{s₀}` and `t_{N + span} ≤ horizon`, every slot window
`[x₀, x₀ + X)` inside `[s₀, N]` has a slot `x > 0` with `t_x ≤ horizon` whose designated proposer
duty is honest and ready for the catch-up duration, with the hold `Δ_AC`. -/
theorem final_query_duty (run : (Sys (goldilocks S) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (index : (K S A).Idx) (gst : Time)
    (hled : FinalLed S A V run index gst)
    {s₀ N : Nat}
    (hs : max ((Sys (goldilocks S) V).ready (K S A) gst run) 0 +
        4 * (S.params (Model.pubOf run.1) hn).Δ ≤
      (S.params (Model.pubOf run.1) hn).ts s₀)
    (hN : (S.params (Model.pubOf run.1) hn).ts
      (N + A.span : Nat) ≤ run.2.horizon) :
    ∀ x₀, s₀ ≤ x₀ → x₀ + (index : Nat) ≤ N + 1 → ∃ x, x₀ ≤ x ∧ x < x₀ + (index : Nat) ∧
      0 < x ∧
      (S.params (Model.pubOf run.1) hn).ts x ≤
        run.2.horizon ∧
      HonestReadyIn run.2.point run.2.key (fun s => run.2.sel (.proposer s)) x
        ((Sys (goldilocks S) V).cDur (K S A) run)
        ((goldilocks S (Model.pubOf run.1)).skel.grid.slotTime x)
            run.2.point.env.ΔAC := by
  have hrec := hled.single
  have hstop : (goldilocks S (Model.pubOf run.1)).skel.grid.slotTime N ≤
      min run.2.horizon run.2.point.horizon -
        (A.span : Time) * (goldilocks S (Model.pubOf run.1)).skel.grid.slotLen := by
    have e : min run.2.horizon run.2.point.horizon = run.2.horizon := min_self _
    rw [← grid_slotTime S V run hn, (goldilocks S (Model.pubOf run.1)).skel.grid.slotTime_add]
      at hN
    rw [e]
    linarith only [hN]
  have hg0 := mul_nonneg (Nat.cast_nonneg (α := Time) A.span)
    (goldilocks S (Model.pubOf run.1)).skel.grid.slotLen_pos.le
  have e0 : ((Pattern.single.span : Nat) : Time) = 0 := rfl
  have hgap := ProtocolBlocks.recurrence_gap hrec (List.mem_singleton.2 rfl) (s₀ := s₀) (N := N)
    (by rw [grid_slotLen S V run hn, grid_slotTime S V run hn]; exact hs)
    (by change _ + ((Pattern.single.span : Nat) : Time) * _ ≤ _
        rw [e0, zero_mul, add_zero]; exact hstop)
    (by change _ + ((Pattern.single.span : Nat) : Time) * _ ≤ _
        rw [e0, zero_mul, add_zero]
        exact hstop.trans ((sub_le_self _ hg0).trans (min_le_right _ _)))
  have hΔ :=
    (S.params (Model.pubOf run.1) hn).toParams.hΔ
  intro x₀ hx₀ hxN
  obtain ⟨x, hxl, hxr, hx⟩ := hgap x₀ hx₀ hxN
  have hxr : x < x₀ + (index : Nat) := hxr
  have hxN : x₀ + (index : Nat) ≤ N + 1 := hxN
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · exfalso
      have hs0 : s₀ = 0 := Nat.eq_zero_of_le_zero (hx₀.trans (hxl.trans h.le))
      subst hs0
      have := le_max_right ((Sys (goldilocks S) V).ready (K S A) gst run) 0
      simp only [AC.ACParams.ts] at hs
      push_cast at hs
      linarith only [hs, this, hΔ]
    · exact h
  have hxts : (S.params (Model.pubOf run.1) hn).ts x ≤
      (S.params (Model.pubOf run.1) hn).ts
        (N + A.span : Nat) :=
    (AC.ts_le_iff _).2 (by exact_mod_cast
      (Nat.le_of_lt_succ (hxr.trans_le hxN)).trans (Nat.le_add_right N A.span))
  exact ⟨x, hxl, hxr, hx0, hxts.trans hN, by
    change HonestReadyIn _ _ _ _ _ _ (((1 : Nat) : Time) * _) at hx
    rwa [Nat.cast_one, one_mul] at hx⟩

/-- **The slots of a final window.** With the latency budget `hlat` of a window of `L = A.span`
slots and the placement `hplace` of a reset `a` at `u_min = slot a + 2k + 5`, two queries of the
final premise (`two_query_placement`) give a seed slot `u > 0` and a window start `s₀ ≥ u + δt`,
with an honest-ready duty at `u` and leaders in time after `s₀` (each at a positive slot within the
horizon): `t_u`, `t_{s₀}` and `t_{s₀ + L}` within the horizon, the drain of `a` before
`t_u ≤ t_{s₀}`, `ḡ + 4Δ ≤ t_u`, `ḡ ≤ t_u + 6Δ`, `ḡ ≤ t_{s₀} + 6Δ`, the query before `t_{s₀}` and
`t_{s₀ + L}`, and the slack `t_{s₀ + L} + Δ ≤ deadline`. -/
theorem final_window_slots (run : (Sys (goldilocks S) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (index : (K S A).Idx) (gst query : Time)
    (hled : FinalLed S A V run index gst)
    (hbounded : query + ((K S A).params.latency .final index : Time) * run.1.ΔAC ≤
      run.2.horizon)
    {a : Time}
    (hlat : query + 4 * ((index : Nat) + A.span) *
        (S.params (Model.pubOf run.1) hn).Δ +
        (S.params (Model.pubOf run.1) hn).Δ ≤
      query + ((K S A).params.latency .final index : Time) * run.1.ΔAC)
    (hplace : max (max ((Sys (goldilocks S) V).ready (K S A) gst run) 0)
        ((goldilocks S (Model.pubOf run.1)).skel.grid.slotTime
          ((S.params (Model.pubOf run.1) hn).slot a +
            2 * (S.params
              (Model.pubOf run.1) hn).k + 5) -
          1) +
        ((((index : Nat) + S.δt : Nat) : Time)) *
          (goldilocks S (Model.pubOf run.1)).skel.grid.slotLen ≤
      query + (goldilocks S (Model.pubOf run.1)).skel.grid.slotLen) :
    let sp := S.params (Model.pubOf run.1) hn
    let G := (goldilocks S (Model.pubOf run.1)).skel.grid
    ∃ (u s₀ : Nat) (O : Set Nat), ProtocolBlocks.TimelyLeaders O A.finalSlots S.δt ∧ 0 < u ∧
      u + sp.toParams.fg.δt ≤ s₀ ∧
      HonestReadyIn run.2.point run.2.key (fun s => run.2.sel (.proposer s)) u
        ((Sys (goldilocks S) V).cDur (K S A) run)
        (G.slotTime u) run.2.point.env.ΔAC ∧
      (∀ j ∈ O, (j ≤ A.span ∧ j + 1 ≠ A.span) ∧ 0 < s₀ + j ∧ sp.ts (s₀ + j : Nat) ≤ run.2.horizon ∧
        HonestReadyIn run.2.point run.2.key (fun s => run.2.sel (.proposer s)) (s₀ + j)
          ((Sys (goldilocks S) V).cDur (K S A) run)
          (G.slotTime (s₀ + j)) run.2.point.env.ΔAC) ∧
      sp.ts u ≤ run.2.horizon ∧ sp.ts s₀ ≤ run.2.horizon ∧
      sp.ts (s₀ + A.span : Nat) ≤ run.2.horizon ∧
      Healing.drainTime sp a ≤ sp.ts u ∧ Healing.drainTime sp a ≤ sp.ts s₀ ∧
      gbar gst + 4 * sp.Δ ≤ sp.ts u ∧ gbar gst ≤ sp.ts u + 6 * sp.Δ ∧
      gbar gst ≤ sp.ts s₀ + 6 * sp.Δ ∧ query < sp.ts s₀ ∧ query < sp.ts (s₀ + A.span : Nat) ∧
      sp.ts (s₀ + A.span : Nat) + sp.Δ ≤
        query + ((K S A).params.latency .final index : Time) * run.1.ΔAC := by
  intro sp G
  have hΔ : (0 : Time) < sp.Δ := sp.toParams.hΔ
  have hlen : (((index.1 : Nat) + A.span : Nat) : Time) * G.slotLen =
      4 * ((index : Nat) + A.span) * sp.Δ := by
    change _ * (4 * run.1.ΔAC) = 4 * _ * run.1.ΔAC
    push_cast
    ring
  have hL : (0 : Time) < G.slotLen := G.slotLen_pos
  have hi : (1 : Time) ≤ ((index : Nat) : Time) := by exact_mod_cast index.1.pos
  have hq :
      max (max ((Sys (goldilocks S) V).ready (K S A) gst run) 0) 0 ≤
        query := by
    have h1 : G.slotLen ≤ ((((index : Nat) + S.δt : Nat) : Time)) * G.slotLen := by
      have : (1 : Time) ≤ ((((index : Nat) + S.δt : Nat) : Time)) := by
        push_cast; linarith only [hi, Int.natCast_nonneg S.δt]
      exact le_mul_of_one_le_left hL.le this
    have := le_max_left
      (max ((Sys (goldilocks S) V).ready (K S A) gst run) 0)
      (G.slotTime (sp.slot a + 2 * sp.k + 5) - 1)
    rw [max_eq_left (le_max_right _ _)]
    linarith only [this, hplace, h1]
  rw [max_eq_left (le_max_right _ _)] at hq
  have hstop : query + (((index.1 : Nat) + A.span : Nat) : Time) * G.slotLen ≤
      run.2.horizon := by rw [hlen]; linarith only [hlat, hbounded, hΔ]
  obtain ⟨u, s₀, humin, hu0, hus, hut₁, hdu, hs₀q, hspan, hds⟩ :=
    ProtocolBlocks.two_query_placement hled hplace hq hstop hstop
  rw [hlen, grid_slotTime S V run hn] at hspan
  rw [grid_slotTime S V run hn] at hs₀q
  -- the time glue
  have hRu : Healing.drainTime sp a ≤ sp.ts u := by
    rw [Healing.drainTime_eq]
    exact (AC.ts_le_iff sp).2 (by exact_mod_cast humin)
  have hgu : gbar gst + 4 * sp.Δ ≤ sp.ts u := by
    have hc := catchUp_le_cDur S A V run hn
    change Regimes.catchUp sp ≤
      (Sys (goldilocks S) V).cDur (K S A) run at hc
    have hready :
        gbar gst + 4 * sp.Δ <
          (Sys (goldilocks S) V).ready (K S A) gst run := by
      change max gst 0 + 4 * sp.Δ <
        max gst 0 + (Sys (goldilocks S) V).cDur (K S A) run + 1
      simp only [Regimes.catchUp] at hc
      linarith only [hc, hΔ]
    have h1 := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hut₁
    rw [grid_slotTime S V run hn] at h1
    linarith only [hready, h1]
  have hus' : u + sp.toParams.fg.δt ≤ s₀ := hus
  have hts : ∀ m n : Nat, m ≤ n → sp.ts m ≤ sp.ts n := fun m n h =>
    (AC.ts_le_iff sp).2 (by exact_mod_cast h)
  have hu₀ : sp.ts u ≤ sp.ts s₀ := hts _ _ ((Nat.le_add_right _ _).trans hus')
  have hb3 : sp.ts (s₀ + A.span : Nat) ≤ run.2.horizon := by
    push_cast at hspan hlat ⊢; linarith only [hspan, hlat, hbounded, hΔ]
  have hb₀ : sp.ts s₀ ≤ run.2.horizon := (hts _ _ (Nat.le_add_right _ _)).trans hb3
  have e1 : (((1 : Nat) : Time) * run.2.point.env.ΔAC) = run.2.point.env.ΔAC := by
    rw [Nat.cast_one, one_mul]
  rw [e1] at hds hdu
  have h3D : sp.ts (s₀ + A.span : Nat) + sp.Δ ≤
      query + ((K S A).params.latency .final index : Time) * run.1.ΔAC := by
    push_cast at hspan hlat ⊢; linarith only [hspan, hlat]
  exact ⟨u, s₀, _, hds, hu0, hus', hdu, fun j hj =>
    ⟨hj.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hu0 ((Nat.le_add_right _ _).trans hus'))
      (Nat.le_add_right _ _), (hts _ _ (Nat.add_le_add_left hj.1.1 _)).trans hb3, hj.2⟩,
    hu₀.trans hb₀, hb₀, hb3, hRu,
    hRu.trans hu₀, hgu, by linarith only [hgu, hΔ], by linarith only [hgu, hu₀, hΔ], hs₀q,
    hs₀q.trans_le (hts _ _ (Nat.le_add_right _ _)), h3D⟩

/-- **The scalar bounds of a final reset.** For a final query
(maturity `hmature`, the deadline within the horizon `hbounded`), with the reset bound
`B = ready + RΔ + 5d` (`R = healthyResetCoeff`, `X` the index):
`0 ≤ ready`, `ḡ ≤ ready`, the snapshot fit `c_z + Δ + 1 ≤ ready + 4Δ`, `ready + 4Δ ≤ B ≤
horizon`; every gap window that the reset frame reads, `t_N + 2Δ < B`, ends within the horizon,
`t_{N + span} ≤ horizon`; and every reset `0 ≤ a ≤ B` has the placement (H3) of the two queries at
`u_min = slot a + 2k + 5`. -/
theorem final_reset_bounds_within (run : (Sys (goldilocks S) V).Run)
    (hn : 1 ≤ Fintype.card V)
    (index : (K S A).Idx) (gst query : Time) {d : Time} {L : Nat}
    (hd0 : 0 ≤ d) (hdL : d ≤ (L : Time) * run.1.ΔAC)
    (hmature :
      (Sys (goldilocks S) V).heal (K S A) .final index gst run +
        5 * (L : Time) * run.1.ΔAC ≤ query + 5 * (A.signGap : Time) * run.1.ΔAC)
    (hbounded : query + ((K S A).params.latency .final index : Time) * run.1.ΔAC ≤
      run.2.horizon) :
    let sp := S.params (Model.pubOf run.1) hn
    let ready := (Sys (goldilocks S) V).ready (K S A) gst run
    let B := ready + (healthyResetCoeff S index : Time) * sp.Δ + 5 * d
    let G := (goldilocks S (Model.pubOf run.1)).skel.grid
    0 ≤ ready ∧ gbar gst ≤ ready ∧ Healing.cutZ sp.toParams gst + sp.Δ + 1 ≤ ready + 4 * sp.Δ ∧
      ready + 4 * sp.Δ ≤ B ∧ B ≤ run.2.horizon ∧
      (∀ N : Nat, sp.ts N + 2 * sp.Δ < B → sp.ts (N + A.span : Nat) ≤ run.2.horizon) ∧
      ∀ a, 0 ≤ a → a ≤ B →
        max (max ready 0) (G.slotTime (sp.slot a + 2 * sp.k + 5) - 1) +
          ((((index : Nat) + S.δt : Nat) : Time)) * G.slotLen ≤ query + G.slotLen := by
  intro sp ready B G
  let X : Nat := (index : Nat)
  set Ld : Nat := healthyDrainLen S index with hLddef
  set D := sp.Δ with hDdef
  have hD : 0 < D := sp.toParams.hΔ
  have hDe : D = run.1.ΔAC := rfl
  have hd : (1 : Time) ≤ run.1.ΔAC := run.1.ΔAC_pos
  have hδeq : sp.toParams.fg.δt = S.δt := rfl
  -- the ready scalar
  have hready : ready = max gst 0 + ((healthyCatchUp S A : Nat) : Time) * run.1.ΔAC + 1 := by
    change max gst 0 + (((healthyCoefficients S A).catchUp : Nat) : Time) * run.1.ΔAC + 1 = _
    rw [healthyCoefficients_catchUp]
  have hcd : (0 : Time) ≤ ((healthyCatchUp S A : Nat) : Time) * run.1.ΔAC :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hd)
  have hr0 : 0 ≤ ready := by
    rw [hready]; linarith only [le_max_right gst 0, hcd]
  have hgr : gbar gst ≤ ready := by
    change max gst 0 ≤ ready
    rw [hready]; linarith only [hcd]
  have hc := catchUp_le_cDur S A V run hn
  have hcz := ProtocolBlocks.cutZ_add_lt_ready_add sp gst ((Sys (goldilocks S) V).cDur (K S A) run)
    (by
      simp only [Regimes.catchUp] at hc
      change 9 * D ≤ (Sys (goldilocks S) V).cDur (K S A) run
      linarith only [hc, hD])
  change Healing.cutZ sp.toParams gst + D + 1 ≤ max ready 0 + 4 * D at hcz
  rw [max_eq_left hr0] at hcz
  -- heal and the coefficient budget, in node delays `D = Δe`
  have hheal : max gst 0 + ((K S A).params.heal .final index : Time) * run.1.ΔAC +
      5 * (L : Time) * run.1.ΔAC ≤ query + 5 * (A.signGap : Time) * run.1.ΔAC := hmature
  have hbud : ((healthyCatchUp S A : Nat) : Time) +
      (16 * (Ld : Time) + 8 * S.k + 28 * S.δt + 28 * X + 56) + 5 * (A.signGap : Time) ≤
      ((K S A).params.heal .final index : Time) := by
    have h : (healthyCatchUp S A : Nat) +
        (16 * healthyDrainLen S index + 8 * S.k + 28 * S.δt + 28 * (index : Nat) + 56) +
        5 * A.signGap ≤ healthyHeal S A .final index := by
      rw [healthyHeal_val, healthyMargin_val]; omega
    have he : (K S A).params.heal .final index = healthyHeal S A .final index := rfl
    rw [he]
    exact_mod_cast h
  set Mf : Time := 16 * (Ld : Time) + 8 * S.k + 28 * S.δt + 28 * X + 56 with hMf
  have hq : ready + Mf * D + 5 * (L : Time) * D - 1 ≤ query := by
    have h1 := mul_le_mul_of_nonneg_right hbud (zero_le_one.trans hd)
    rw [hready, hDe]; linarith only [h1, hheal]
  have hqh : query ≤ run.2.horizon := by
    linarith only [hbounded, (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hd) :
      (0 : Time) ≤ ((K S A).params.latency .final index : Time) * run.1.ΔAC)]
  -- the reset bound `B`
  have hBeq : B = ready + (16 * (Ld : Time) + 16 * S.δt + 16 * X + 40) * D + 5 * d := by
    change ready + (healthyResetCoeff S index : Time) * D + 5 * d = _
    rw [healthyResetCoeff_val]; push_cast; ring
  have hX1 : (1 : Time) ≤ X := by exact_mod_cast index.1.pos
  have hLd0 : (0 : Time) ≤ Ld := Nat.cast_nonneg _
  have hslack : 0 ≤ 8 * (S.δt + X : Time) * D := by positivity
  -- the final latency pays for the span of the last gap window
  have hBc : B + 4 * (A.span : Time) * D ≤ run.2.horizon := by
    have hl : 4 * (A.span : Time) * D ≤
        ((K S A).params.latency .final index : Time) * run.1.ΔAC := by
      rw [← hDe]
      refine mul_le_mul_of_nonneg_right ?_ hD.le
      change 4 * (A.span : Time) ≤ ((4 * ((index.1 : Nat) + A.span) + 1 : Nat) : Time)
      push_cast
      linarith only [Nat.cast_nonneg (α := Time) (index.1 : Nat)]
    have hdL' : d ≤ (L : Time) * D := hDe.symm ▸ hdL
    have hf : (16 * (Ld : Time) + 16 * S.δt + 16 * X + 40) * D + D ≤ Mf * D := by
      rw [← add_one_mul]
      refine mul_le_mul_of_nonneg_right ?_ hD.le
      rw [hMf]
      linarith only [Nat.cast_nonneg (α := Time) S.k, Nat.cast_nonneg (α := Time) S.δt,
        Nat.cast_nonneg (α := Time) X]
    have h1D : (1 : Time) ≤ D := hD
    rw [hBeq]
    linarith only [hf, hq, hbounded, hl, hdL', h1D]
  have hBh : B ≤ run.2.horizon := by
    linarith only [hBc, mul_nonneg (mul_nonneg (by decide : (0 : Time) ≤ 4)
      (Nat.cast_nonneg (α := Time) A.span)) hD.le]
  have h4B : ready + 4 * D ≤ B := by
    have : (4 : Time) * D ≤ (16 * (Ld : Time) + 16 * S.δt + 16 * X + 40) * D :=
      mul_le_mul_of_nonneg_right (by linarith only [hLd0, hX1, Nat.cast_nonneg (α := Time) S.δt])
        hD.le
    rw [hBeq]; linarith only [this, hd0]
  -- the horizon of the gap windows that the reset frame reads
  have hgapN : ∀ N : Nat, sp.ts N + 2 * D < B → sp.ts (N + A.span : Nat) ≤ run.2.horizon := by
    intro N hN
    have : sp.ts (N + A.span : Nat) = sp.ts N + 4 * (A.span : Time) * D := by
      simp only [AC.ACParams.ts]; push_cast; ring
    rw [this]; linarith only [hN, hBc, hD]
  refine ⟨hr0, hgr, hcz, h4B, hBh, hgapN, fun a ha0 hab => ?_⟩
  -- the placement (H3)
  have hsa : sp.ts (sp.slot a : Int) ≤ a := (AC.ts_le_iff_le_slot sp ha0 _).2 le_rfl
  have hseed : G.slotTime (sp.slot a + 2 * sp.k + 5) ≤ a + 4 * D * (2 * S.k + 5) := by
    rw [show sp.slot a + 2 * sp.k + 5 = sp.slot a + 2 * S.k + 5 from rfl,
      grid_slotTime S V run hn]
    simp only [AC.ACParams.ts] at hsa ⊢
    rw [← hDdef] at hsa ⊢
    push_cast; linarith only [hsa]
  rw [grid_slotLen S V run hn, max_eq_left hr0]
  push_cast
  apply add_le_of_le_sub_right
  apply max_le
  · have : (4 * (X : Time) + 4 * S.δt) * D ≤ Mf * D := by
      apply mul_le_mul_of_nonneg_right _ hD.le
      rw [hMf]
      linarith only [hLd0, Nat.cast_nonneg (α := Time) S.k, Nat.cast_nonneg (α := Time) S.δt,
        Nat.cast_nonneg (α := Time) X]
    have h1D : (1 : Time) ≤ D := hD
    have hL : 0 ≤ 5 * (L : Time) * D := mul_nonneg (by positivity) hD.le
    linarith only [this, hq, h1D, hL]
  · have : (16 * (Ld : Time) + 16 * S.δt + 16 * X + 40) * D + 4 * D * (2 * S.k + 5) +
        (X + S.δt) * (4 * D) - 4 * D ≤ Mf * D := by rw [hMf]; linear_combination hslack
    rw [hBeq] at hab
    have hdL' : d ≤ (L : Time) * D := hDe.symm ▸ hdL
    linarith only [this, hab, hseed, hq, hdL']

end Consensus.Goldilocks.Obligations

end
