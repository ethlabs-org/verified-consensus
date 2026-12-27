module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut

public section

/-! # Bounded high-origin seeds from the reset signing

The signer need only be honest at its signing. The earlier report is read on that
signer's prefix, and its high origin is honest at its own writing cut.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g a b : Time}

/-- The reset signing supplies a high origin written by the reset time, at most `k` slots after the
start `a`. -/
theorem ResetPremisesUpTo.reset_seed_at
    (hp : ResetPremisesUpTo tr H proposer dg g a b) :
    ∃ v r l O, HighOrigin tr H g v r l O ∧ tr.time r ≤ a + 4 * (sp.k : Time) * sp.Δ ∧
      tr.time r ≤ b ∧ l ≤ sp.slot a + sp.k := by
  obtain ⟨t, ⟨⟨y, k, att, hyz, hs, hh, hka⟩, -⟩, hta, htb⟩ := hp.reset.reset
  have ha0 : 0 ≤ a := by
    linarith [hp.reset.cutZ_lt, ProtocolBlocks.lt_cutZ sp g, AC.gbar_nonneg g, sp.toParams.hΔ]
  have hwin := ProtocolBlocks.add_window_lt_ts (sp := sp) ha0
  have hy := hp.run.antitone (le_max_right _ _) hyz
  have hr := hp.run.upTo (hp.run.time_nonneg k)
  obtain ⟨r, hkr, hrt, ell, C, E, hto, _, _, _, _, _, _, _, hCa⟩ :=
    Healing.signAt_report_entry hr hy ((RunTrace.upTo_signAt tr).mpr ⟨le_rfl, hs⟩)
  have hrk : r ≤ k := by omega
  have hrt' : tr.time r ≤ tr.time k := hp.run.time_mono hrk
  have hCa' : HZ tr H g + 1 ≤ ((tr.state y r).fg.σ C.root).h := by
    rw [RunTrace.upTo_state_of_le hp.run.time_mono hrt'] at hCa
    omega
  -- the reset time is inside the deep quarantine: below `b`, or below the drain of `a`
  have hq : ∀ D, sp.deepDepth = some D → tr.time r ≤ cutZ sp.toParams g + 4 * D * sp.Δ := by
    intro D hD
    refine (hrt'.trans hka.le).trans ?_
    rcases hp.deepCover D hD with hbq | hc
    · exact htb.trans hbq
    · have hd : sp.ts (sp.slot a + sp.k + 1 : Nat) ≤ Healing.drainTime sp a := by
        rw [Healing.drainTime_eq]
        exact (AC.ts_le_iff sp).mpr (by push_cast; omega)
      have := hc.drain_le D hD
      have := sp.toParams.hΔ
      linarith
  obtain ⟨io, hio, l, O, D, CV, ho, _, hfl, _, _⟩ := hp.high_report_origin_of_quarantine_at
    (hp.run.antitone (max_le_max le_rfl hrt') hyz) ((toFGAt_upTo_iff hp.run.time_mono hrt').mp hto)
    (hrt'.trans (hka.le.trans htb)) hCa' hq
  have hit : tr.time io ≤ t := (hp.run.time_mono (hio.le.trans hrk)).trans hka.le
  refine ⟨y, io, l, O, ho, hit.trans hta, hit.trans htb, ?_⟩
  have hl := (AC.ts_lt_iff sp).mp (((ProposalImpl.ts_le_of_fastLock_at hp.run hfl).trans
    (hit.trans hta)).trans_lt hwin)
  omega

/-- Every post-drain slot has a reset seed strictly before its start. -/
theorem ResetPremisesUpTo.reset_seed_before_slot_at
    (hp : ResetPremisesUpTo tr H proposer dg g a b) {u : Nat}
    (hR : drainTime sp a ≤ sp.ts u) :
    ∃ v r l O, HighOrigin tr H g v r l O ∧ tr.time r ≤ b ∧ l < u ∧
      tr.time r < sp.ts u := by
  obtain ⟨v, r, l, O, ho, hra, hrb, hl⟩ := hp.reset_seed_at
  have ha0 : 0 ≤ a := by
    linarith [hp.reset.cutZ_lt, ProtocolBlocks.lt_cutZ sp g, AC.gbar_nonneg g, sp.toParams.hΔ]
  have hsu : sp.slot a + sp.k + 1 ≤ u := by
    rw [Healing.drainTime_eq] at hR
    have := (AC.ts_le_iff sp).mp hR
    omega
  exact ⟨v, r, l, O, ho, hrb, by omega,
    (hra.trans_lt (ProtocolBlocks.add_window_lt_ts ha0)).trans_le
      ((AC.ts_le_iff sp).mpr (by exact_mod_cast hsu))⟩

end Consensus.Goldilocks.Healing.Growing

end
