module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.WindowFieldsUpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedToFG
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.ReportCoverDelayed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.WindowCrossing
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SeedHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Supply.Fields
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.AnchorStepsGap
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The seed height of the route-A window, under growing faults

On the canonical growing trace, an honest seed proposal `Q` at a slot `u` after the
drain, and an honest proposal `P₀` at a slot `s₀ ≥ u + δt` by the horizon `b`, give
`H_z + 2 ≤ σ[P₀].h` at the proposer of `P₀` just after its proposal cut
(`seed_height_held_delayed_at`, the height witness of `anchorSteps_gap_delayed_at`). -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
variable {hold : Time}

/-- **The seed height** under growing faults, from a calendar whose reports arrive within the
timeout budget. With the finite reset premises, the HS premises through `b` (`ḡ_S ≤ t_u + 6Δ`), an
honest seed proposal `Q` at slot `u > 0` with `drainTime a ≤ t_u` and `ḡ + 4Δ ≤ t_u`, and an honest
proposal `P₀` at slot `s₀ ≥ u + δt` with `t_{s₀} ≤ b` (`2 ≤ δt`): a holder of `P₀` honest just after
its proposal cut has `H_z + 2 ≤ σ[P₀].h`. -/
theorem seed_height_held_delayed_at {g ΔR a b gS ΔF hold : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔR a b cm βK hold)
    (hpass : HonestPass tr H b)
    {sign : Fin sp.n → Time → Bool} (hcal : RunTrace.SignCalendarAt tr proposer dg H sign)
    (hs : Healing.Growing.HSSharedUpTo tr H dg gS ΔF b hold)
    (hhold : 0 ≤ hold)
    (hδ : 2 ≤ sp.toParams.fg.δt) {u s₀ G : Nat}
    (hgap : SignGapAt sp.toParams sign G (sp.ts u + 6 * sp.Δ))
    (htd : 6 * sp.Δ + G * sp.Δ + ΔF ≤ 4 * sp.Δ * (sp.toParams.fg.δt : Time))
    (hcr : 7 * sp.Δ + G * sp.Δ ≤ 4 * sp.Δ * (sp.toParams.fg.δt : Time))
    {Q P₀ : AC.Blk sp.n (List (FG.Att sp.n))}
    (hQ : Healing.Growing.HonestProposalRun tr H proposer u Q) (hu : 0 < u)
    (hR : Healing.drainTime sp a ≤ sp.ts u) (hgu : gbar g + 4 * sp.Δ ≤ sp.ts u)
    (hP₀ : Healing.Growing.HonestProposalRun tr H proposer s₀ P₀)
    (hus : u + sp.toParams.fg.δt ≤ s₀) (hb : sp.ts s₀ ≤ b)
    (hgS : gbar gS ≤ sp.ts u + 6 * sp.Δ) :
    ∃ y k, y ∈ H (tr.time k) ∧ P₀ ∈ (tr.state y k).fg.tree ∧
      Healing.Growing.HZ tr H g + 2 ≤ ((tr.state y k).fg.σ P₀.root).h := by
  classical
  have hrun := hp.run
  have hnc := hp.noColl
  have hΔ := sp.toParams.hΔ
  have hG : (0 : Time) ≤ G * sp.Δ := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  have hts : sp.ts u + 4 * sp.Δ * (sp.toParams.fg.δt : Time) ≤ sp.ts s₀ :=
    (ts_add_gap u _).ge.trans (Compose.ts_le_ts hus)
  have hd := hs.sync.deltaF
  have hho := hs.sync.hold_le
  have hubG : sp.ts u + 6 * sp.Δ + G * sp.Δ ≤ b := by linarith
  -- the seed below the parent of `P₀`, in the proposer's store at the proposal cut
  obtain ⟨hQH, hQs, -, hPg, -, hczu, hun⟩ := drained_anchor_facts_at hp hQ hR (by linarith)
  obtain ⟨kX, Pr, hkX, hpH, htk, ht, hXm, hpar, hPr, hQst, hQPrs⟩ :=
    later_anchor_parent_at hp hQ hP₀ hR (by omega) hb
  obtain ⟨-, -, he⟩ := accept_of_proposesAt_at hrun hnc hpH hkX
  have h0 := hrun.time_nonneg kX
  have hle0 : ∀ q < kX, tr.time q ≤ tr.time kX := fun _ hq => hrun.time_mono hq.le
  have hle1 : ∀ q < kX + 1, tr.time q ≤ tr.time kX := fun _ hq => hrun.time_mono (by omega)
  have hr := Healing.Growing.fg_reachable_at hrun h0 hle0 hpH
  have hR1 : Healing.drainTime sp a ≤ sp.ts (u + 1 : Nat) :=
    hR.trans (Compose.ts_le_ts u.le_succ)
  -- the seed is above the reset seed `O`, so high
  obtain ⟨v, r, l, O, ho, -, -, hrt⟩ := hp.reset_seed_before_slot_at hR
  have hOQ := Healing.Growing.old_origin_below_unanimous_at hp hQH hun hgu hR1 (by linarith) ho hrt
  have hQh : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state (proposer s₀) kX).fg.σ Q.root).h :=
    hp.high_of_anc_at ho h0 hle0 hpH hQst hOQ
  have hstep : sp.toParams.fg.stateTransition
      ((tr.state (proposer s₀) kX).fg.σ Pr.root) P₀.fgView =
        some ((tr.state (proposer s₀) (kX + 1)).fg.σ P₀.root) := by
    obtain ⟨Pr', hPr', hPrr, hst⟩ :=
      (Healing.Growing.fg_reachable_at hrun h0 hle1 hpH).step_σ hXm hpar
    obtain rfl := (Compose.Growing.honest_blocks_coherent hrun hnc).1
      ⟨_, kX + 1, _, h0, hle1, hpH, hPr'⟩ ⟨_, kX, _, h0, hle0, hpH, hPr⟩ hPrr
    rwa [← Healing.Growing.σ_eq_honest_at hrun hnc h0 hle0 hpH h0 hle1 hpH hPr hPr'] at hst
  refine ⟨_, kX + 1, ht ▸ hpH, hXm, Generic.seed_height_of_reports
    (Compose.Growing.SleepyKernel.stock_geometry hrun hnc b)
    (d := sp.ts u + 6 * sp.Δ + G * sp.Δ + hold) hubG h0 (htk ▸ hb) hle0 hpH hQst
    hQPrs hQh hstep (sp.toParams.quorum.mono (Finset.monotone_filter_right _ fun _ _ h =>
      hrun.antitone (by linarith) h) (hpass _ _ _ _ hpH (htk ▸ hb) hkX hPr hpar))
    ?_ hrun.time_nonneg (fun _ _ h => hrun.time_mono h.le) (fun x r C hrep hrt' hx _ hQC hlt => ?_)
    ?_ fun hPr1 => ?_⟩
  · rcases Healing.Growing.report_cover_delayed_of_unanimous_at hp hcal hgap hQH hQs hu hPg hun hgu
        hR1 hubG with hall | ⟨x, r, e, C, hx, hto, hrt', hQC, hlt⟩
    · refine Or.inl fun z hz => ?_
      have hzH : z ∈ H (sp.ts u + 6 * sp.Δ + G * sp.Δ) := hrun.antitone (by linarith) hz
      obtain ⟨r, e, R, hto, hrt, hQR⟩ := hall z hzH
      have hzr := hrun.antitone hrt hzH
      exact ⟨r, R, (Generic.reportAt_iff_toFGAt hrun hzr).mpr ⟨e, hto⟩, hrt, hzr,
        Healing.Growing.toFG_mem_tree_at hrun hzr hto, hQR⟩
    · have hxr := hrun.antitone (le_max_right _ _) hx
      exact Or.inr ⟨x, r, C, (Generic.reportAt_iff_toFGAt hrun hxr).mpr ⟨e, hto⟩, hrt', hxr,
        Healing.Growing.toFG_mem_tree_at hrun hxr hto, hQC, hlt⟩
  · obtain ⟨ell, hto⟩ := (Generic.reportAt_iff_toFGAt hrun hx).mp hrep
    exact parent_height_above_crossing_at hp hP₀ hpH hpar hPr hb hQst (hQs ▸ hR) hx hto
      (by linarith) hQC hlt
  · intro E hE hEr _ hEh hETe hPr1 z hzH' r R hreport hrt' hzr hRm hER hRh
    obtain ⟨ell, hrep⟩ := (Generic.reportAt_iff_toFGAt hrun hzr).mp hreport
    have hEhT := hQh.trans_eq hEh.symm
    have hzrz : z ∈ H (max (Healing.cutZ sp.toParams g) (tr.time r)) :=
      hrun.antitone (max_le (by linarith) (by linarith)) hzH'
    have hrb : tr.time r ≤ b := hrt'.trans hubG
    have ho' := hp.high_or_covered_at hzrz hrep hrb (hEhT.trans_eq hRh.symm)
    have hB : R ∈ tr.HonestBlocksAt H := Compose.Growing.mem_honestBlocksAt hrun hzr hRm
    obtain ⟨j, att, hsg, hjt, hah⟩ :=
      hp.sign_of_report_at hzrz hrep hrb h0 hle0 hpH hE rfl hETe hEhT hER hRh ho' hER
    obtain ⟨_, haT, _⟩ :=
      hp.row_target_of_sign_at (hrun.antitone (max_le_max le_rfl hjt) hzrz) hsg (hjt.trans hrb)
        h0 hle0 hpH hE rfl hETe hEhT ho' hB hER hah
    exact Healing.Growing.signed_row_progress_upTo_at hrun hs hhold (by linarith) hpH hkX
      (by linarith) (htk ▸ hb) hpar hPr hzH' hsg (hjt.trans hrt') (hah.trans (hEh.trans hPr1.symm))
      (haT.trans (hEr.trans (Healing.Th_eq_of_anc hr hQPrs hPr1).symm))
  · change ((tr.state (proposer s₀) kX).fg.σ Pr.root).ThSlot + sp.toParams.fg.δt ≤ P₀.slot
    rw [ProtocolBlocks.ThSlot_eq_of_anc hr hQPrs hPr1, honestProposalRun_slot_at hP₀]
    have := ProtocolBlocks.ThSlot_le_slot hr hQst
    omega

end Consensus.Goldilocks.Obligations.Growing

end
