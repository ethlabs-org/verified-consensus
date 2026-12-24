module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.WindowFieldsUpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.RowSupply
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedToFG
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.ReportCoverDelayed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.AnchorStepsGap
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.WindowCrossing
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The route-A anchor steps at a gap `c`, under growing faults

The growing form of `Obligations/AnchorStepsGap`. A height witness is an honest holder at a cut,
honest at that cut's time; replay states of a block agree across independently honest holders
(`Healing.Growing.σ_eq_honest_at`), so a height bound read at one holder is read at every other.

The signing gap is paid at each report deadline. `anchorSteps_gap_delayed_at` links the four
anchors at `s₀ + [0, c, 2c, 3c]` using the budget `6Δ + G·Δ + ΔF ≤ 4Δ·c`. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
variable {hold : Time}

/-- A height bound on `A` at one holder honest at its cut holds at every other. -/
private theorem height_at_holder {g ΔR a b : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔR a b cm βK hold)
    {p : Fin sp.n} {kX : Nat} (hpX : p ∈ H (tr.time kX)) {A : AC.Blk sp.n (List (FG.Att sp.n))}
    (hAp : A ∈ (tr.state p kX).fg.tree) {c : Nat}
    (hh : ∃ y k, y ∈ H (tr.time k) ∧ A ∈ (tr.state y k).fg.tree ∧
      c ≤ ((tr.state y k).fg.σ A.root).h) : c ≤ ((tr.state p kX).fg.σ A.root).h := by
  obtain ⟨y, k, hy, hAy, hc⟩ := hh
  rwa [← Healing.Growing.σ_eq_honest_at hp.run hp.noColl (hp.run.time_nonneg k)
    (fun _ hq => hp.run.time_mono hq.le) hy (hp.run.time_nonneg kX)
    (fun _ hq => hp.run.time_mono hq.le) hpX hAy hAp]

/-- **One route-A anchor step**, with reports delayed by the signing calendar and no additional
row delay. Honest proposals `A` at slot `s` and `X` at slot `s' ≥ s + 2`, after the drain and by the
horizon, with `H_z + 2 ≤ σ[A].h` at a holder honest at its cut, rows signed by `t_s + 6Δ + G·Δ`
delivered to `X`'s proposer (`hdel`), and a higher report by then seen by it (`hcr`): the height at
`X` is above the height at `A`. -/
private theorem anchorStep_gap_delayed_at {g ΔR a b gS ΔF hold : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔR a b cm βK hold)
    (hpass : HonestPass tr H b)
    {sign : Fin sp.n → Time → Bool} (hcal : RunTrace.SignCalendarAt tr proposer dg H sign)
    (hs : Healing.Growing.HSSharedUpTo tr H dg gS ΔF b hold)
    (hhold : 0 ≤ hold) {s s' G : Nat} (hss : s + 2 ≤ s')
    (hgap : SignGapAt sp.toParams sign G (sp.ts s + 6 * sp.Δ))
    (hdel : sp.ts s + 6 * sp.Δ + G * sp.Δ + ΔF ≤ sp.ts s')
    (hcr : sp.ts s + 7 * sp.Δ + G * sp.Δ ≤ sp.ts s')
    {A X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hA : Healing.Growing.HonestProposalRun tr H proposer s A)
    (hX : Healing.Growing.HonestProposalRun tr H proposer s' X)
    (hR : Healing.drainTime sp a ≤ sp.ts s) (hb : sp.ts s' ≤ b)
    (hgS : gbar gS ≤ sp.ts s + 6 * sp.Δ)
    (hh : ∃ y k, y ∈ H (tr.time k) ∧ A ∈ (tr.state y k).fg.tree ∧
      Healing.Growing.HZ tr H g + 2 ≤ ((tr.state y k).fg.σ A.root).h) :
    AnchorStepAt tr H A X := by
  classical
  have hrun := hp.run
  have hnc := hp.noColl
  have hΔ := sp.toParams.hΔ
  have hG : (0 : Time) ≤ G * sp.Δ := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  have hho := hs.sync.hold_le
  obtain ⟨hAH, hAs, hu, hAg, hgu, hcz, hun⟩ := drained_anchor_facts_at hp hA hR (by linarith)
  obtain ⟨kX, Pr, hkX, hpX, htX, ht, hXm, hpar, hPr, hAp, hAPr⟩ :=
    later_anchor_parent_at hp hA hX hR hss hb
  have hhA := height_at_holder hp hpX hAp hh
  have h0 := hrun.time_nonneg kX
  have hle0 : ∀ q < kX, tr.time q ≤ tr.time kX := fun _ hq => hrun.time_mono hq.le
  have hle1 : ∀ q < kX + 1, tr.time q ≤ tr.time kX := fun _ hq => hrun.time_mono (by omega)
  have hr := Healing.Growing.fg_reachable_at hrun h0 hle0 hpX
  have hr1 := Healing.Growing.fg_reachable_at hrun h0 hle1 hpX
  refine anchorStepAt_iff.mpr ⟨_, kX, kX + 1, hpX, ht ▸ hpX, hAp, hXm, ?_⟩
  have hle := Healing.h_le_of_store_anc hr hAPr
  rcases hle.lt_or_eq' with hlt | heq
  · have hPrm := Healing.Growing.mem_of_honest_anc_at hrun hnc h0 hle1 hpX (.single
      ⟨⟨_, kX, _, h0, hle0, hpX, hPr⟩, ⟨_, kX + 1, _, h0, hle1, hpX, hXm⟩, hpar⟩) hXm
    have hle' := Healing.h_le_of_store_anc hr1 (.single ⟨hPrm, hXm, hpar⟩)
    rw [← Healing.Growing.σ_eq_honest_at hrun hnc h0 hle0 hpX h0 hle1 hpX hPr hPrm] at hle'
    omega
  -- a higher report above `A` by `t_s + 6Δ + GΔ` contradicts `heq`
  have hcross {x r e C} (hx : x ∈ H (tr.time r)) (hto : AC.ToFGAt tr.projAC x r e C)
      (hrt : tr.time r ≤ sp.ts s + 6 * sp.Δ + G * sp.Δ) (hAC : Anc (tr.HonestBlocksAt H) A C) :
      ¬((tr.state x r).fg.σ A.root).h < ((tr.state x r).fg.σ C.root).h := fun hlt =>
    (parent_height_above_crossing_at hp hX hpX hpar hPr hb hAp (hAs ▸ hR) hx hto (by linarith) hAC
      hlt).ne' heq
  have hall := (Healing.Growing.report_cover_delayed_of_unanimous_at hp hcal hgap hAH hAs hu hAg
    hun hgu (hR.trans (Compose.ts_le_ts s.le_succ)) (by linarith)).resolve_right
      fun ⟨x, r, e, C, hx, hto, hrt, hAC, hlt⟩ =>
        hcross (hrun.antitone (le_max_right _ _) hx) hto hrt hAC hlt
  obtain ⟨E, hE, hEr, hEA, hEh, hETh, hEJ, hEhj⟩ := ProtocolBlocks.entry_J_hj hr hAp
  have hreports : ∀ z, z ∈ H (max (Healing.cutZ sp.toParams g) (sp.ts s + 6 * sp.Δ + G * sp.Δ)) →
      ∃ r ell C, AC.ToFGAt tr.projAC z r ell C ∧ tr.time r ≤ sp.ts s + 6 * sp.Δ + G * sp.Δ ∧
        Anc (tr.HonestBlocksAt H) E C ∧ ((tr.state z r).fg.σ C.root).h =
          ((tr.state (proposer s') kX).fg.σ E.root).h := by
    intro z hzz
    have hz := hrun.antitone (le_max_right _ _) hzz
    obtain ⟨r, e, R, hto, hrt, hAR⟩ := hall z hz
    have hzr : z ∈ H (tr.time r) := hrun.antitone hrt hz
    have hleR : ∀ q < r, tr.time q ≤ tr.time r := fun _ hq => hrun.time_mono hq.le
    have hr0 := hrun.time_nonneg r
    refine ⟨r, e, R, hto, hrt,
      (Healing.Growing.honest_anc_of_store_anc_at h0 hle0 hpX hEA).trans hAR, ?_⟩
    have hRz := Healing.Growing.toFG_mem_tree_at hrun hzr hto
    have hAz := Healing.Growing.mem_of_honest_anc_at hrun hnc hr0 hleR hzr hAR hRz
    rw [← (Healing.h_le_of_store_anc (Healing.Growing.fg_reachable_at hrun hr0 hleR hzr)
      (Healing.Growing.store_anc_of_honest_anc_at hrun hnc hr0 hleR hzr hAR hRz)).eq_of_not_lt
        (hcross hzr hto hrt hAR), Healing.Growing.σ_eq_honest_at hrun hnc hr0 hleR hzr h0 hle0 hpX
          hAz hAp, hEh]
  -- the same-height reports supply rows for the entry `E` of `A`
  rcases (hp.rowSupplyWithin_zero hhold).supply h0 hle0 hpX hE rfl (hETh.trans hEr.symm) (by omega)
      (fun ⟨_, h2⟩ => by omega) (by linarith [AC.gbar_nonneg g]) (by linarith) hreports with
    hids | ⟨x, r, e, C, hx, hto, hdr, hrD, hlt⟩
  · -- the nodes honest at the proposal pass at `Pr`, and each has signed its row
    obtain ⟨hPrJ, hPrhj⟩ := ProtocolBlocks.J_hj_eq_of_anc hr hAPr heq
    rw [add_zero] at hids
    have hj := (Healing.Growing.justify_of_signed_rows'_upTo_at hrun hs hhold
      (v := sp.ts s + 6 * sp.Δ + G * sp.Δ) (by linarith) hpX hkX (by linarith) (htX ▸ hb) hpar _
      (hpass _ _ _ _ hpX (htX ▸ hb) hkX hPr hpar) fun z hz => by
        have hzd : z ∈ H (max (Healing.cutZ sp.toParams g)
            (sp.ts s + 6 * sp.Δ + G * sp.Δ + hold)) :=
          hrun.antitone (max_le (by linarith) (by linarith)) (Finset.mem_filter.1 hz).2
        obtain ⟨att, j, hsig, -, hah, haT, hato, hjt, hfin⟩ := hids z hzd
        refine ⟨j, att, hrun.antitone (le_max_right _ _) hzd, hsig, hjt,
          hah.trans (hEh.trans heq.symm), haT.trans (hEr.trans (Healing.Th_eq_of_anc hr hAPr
            heq).symm), hato, fun ⟨h1, h2⟩ _ => ?_⟩
        rw [hfin ⟨by omega, by omega⟩, hEJ, hEhj, hPrJ, hPrhj]).1
    rw [(accept_of_proposesAt_at hrun hnc hpX hkX).2.2] at hj
    have := ProtocolBlocks.hj_lt_h hr1 hXm
    omega
  · -- a delayed vote used a higher source: its report lifts `X`'s parent above the entry
    have := parent_height_above_report_at hp hX hpX hpar hPr hb hx hto (by linarith) (by linarith)
      hlt
    omega

/-- The three anchor steps with a signing-gap bound at each public anchor. Reports carry
the calendar delay; the same-report rows have delay zero. -/
theorem anchorSteps_gap_delayed_at {g ΔR a b gS ΔF hold : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔR a b cm βK hold)
    (hpass : HonestPass tr H b)
    {sign : Fin sp.n → Time → Bool} (hcal : RunTrace.SignCalendarAt tr proposer dg H sign)
    (hs : Healing.Growing.HSSharedUpTo tr H dg gS ΔF b hold)
    (hhold : 0 ≤ hold)
    {c G : Nat} (hc2 : 2 ≤ c)
    (hdel : 6 * sp.Δ + G * sp.Δ + ΔF ≤ 4 * sp.Δ * c)
    (hrelay : 7 * sp.Δ + G * sp.Δ ≤ 4 * sp.Δ * c) {s₀ : Nat}
    (hgap : ∀ s, s₀ ≤ s → s ≤ s₀ + 2 * c →
      SignGapAt sp.toParams sign G (sp.ts s + 6 * sp.Δ))
    {P : Fin 4 → AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : ∀ i, Healing.Growing.HonestProposalRun tr H proposer
      (s₀ + ![0, c, 2 * c, 3 * c] i) (P i))
    (hR : Healing.drainTime sp a ≤ sp.ts s₀) (hb : sp.ts (s₀ + 3 * c : Nat) ≤ b)
    (hgS : gbar gS ≤ sp.ts s₀ + 6 * sp.Δ)
    (hh₀ : ∃ y k, y ∈ H (tr.time k) ∧ P 0 ∈ (tr.state y k).fg.tree ∧
      Healing.Growing.HZ tr H g + 2 ≤ ((tr.state y k).fg.σ (P 0).root).h) :
    ∀ i : Fin 3, AnchorStepAt tr H (P i.castSucc) (P i.succ) := by
  have hmono {m n : Nat} (h : m ≤ n) : sp.ts m ≤ sp.ts n := Compose.ts_le_ts h
  have step {s t : Nat} {A X : AC.Blk sp.n (List (FG.Att sp.n))} (hs₀ : s₀ ≤ s)
      (hs₂ : s ≤ s₀ + 2 * c) (hst : t = s + c)
      (hA : Healing.Growing.HonestProposalRun tr H proposer s A)
      (hX : Healing.Growing.HonestProposalRun tr H proposer t X)
      (hh : ∃ y k, y ∈ H (tr.time k) ∧ A ∈ (tr.state y k).fg.tree ∧
        Healing.Growing.HZ tr H g + 2 ≤ ((tr.state y k).fg.σ A.root).h) :
      AnchorStepAt tr H A X := by
    have hts := hst ▸ ts_add_gap (sp := sp) s c
    exact anchorStep_gap_delayed_at hp hpass hcal hs hhold (by omega) (hgap s hs₀ hs₂)
      (by linarith) (by linarith) hA hX (hR.trans (hmono hs₀)) ((hmono (by omega)).trans hb)
      (by linarith [hmono hs₀]) hh
  -- an anchor step carries the height bound to its later anchor
  have next {A X : AC.Blk sp.n (List (FG.Att sp.n))} (h : AnchorStepAt tr H A X)
      (hh : ∃ y k, y ∈ H (tr.time k) ∧ A ∈ (tr.state y k).fg.tree ∧
        Healing.Growing.HZ tr H g + 2 ≤ ((tr.state y k).fg.σ A.root).h) :
      ∃ y k, y ∈ H (tr.time k) ∧ X ∈ (tr.state y k).fg.tree ∧
        Healing.Growing.HZ tr H g + 2 ≤ ((tr.state y k).fg.σ X.root).h := by
    obtain ⟨z, j, j', hz, hz', hA, hX, hlt⟩ := anchorStepAt_iff.mp h
    have := height_at_holder hp hz hA hh
    exact ⟨z, j', hz', hX, by omega⟩
  have st0 := step le_rfl (by omega) rfl (hP 0) (hP 1) hh₀
  have h1 := next st0 hh₀
  have st1 := step (s := s₀ + c) (t := s₀ + 2 * c) (by omega) (by omega) (by omega) (hP 1) (hP 2) h1
  have st2 := step (s := s₀ + 2 * c) (t := s₀ + 3 * c) (by omega) le_rfl (by omega) (hP 2) (hP 3)
    (next st1 h1)
  intro i
  fin_cases i
  exacts [st0, st1, st2]

end Consensus.Goldilocks.Obligations.Growing

end
