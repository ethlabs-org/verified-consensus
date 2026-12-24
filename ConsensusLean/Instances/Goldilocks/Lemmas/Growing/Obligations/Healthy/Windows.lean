module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The reset's service windows under growing faults

The AC catch-up window at the reset on the prefix through a read time
(`catch_window_at_reset_at`) and the reset's windows (`ResetPremisesUpTo.windows_at_reset_at`).
The synchrony and catch windows on the prefix (`sync_window_at_reset_at`,
`catch_window_at_gbar_at`) and the healthy AC base (`healthy_base_of_reset_catch_before_at`) are
proved in `Healthy/PrefixBase`, re-exported here.
The restart bound reads each node's honesty at its own time (`restart_le_before_at`). -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {g ΔF a : Time}
variable {hold : Time}

/-- **Catch at the reset on the prefix through `t`**: an acceptance before the reset `a` by a
validator honest at `t` is accepted before `a + 2Δ` by every validator honest at `t` whose
finalized block it extends, as observed at a call in `[a + 2Δ, t]`. Before `ḡ` this is the run's
catch-up (at the first cut from `ḡ + 2Δ ≤ t`); after `ḡ`, the prefix's acceptance relay, with the
restarts no later than the reset. -/
private theorem catch_window_at_reset_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {b : Time} (hs : ResetService tr H g ΔF b hold) (hc : CatchRun tr H g (2 * sp.Δ))
    {t : Time} (ht0 : 0 ≤ t) (hca : cutZ sp.toParams g < a)
    (hrestart : ∀ y k, y ∈ H (tr.time k) → tr.RestartAt y k → tr.time k ≤ t →
      tr.time k ≤ sp.ts (sp.slot (gbar g) + 1 : Nat)) :
    CatchACWindowBefore (tr.projAC.upTo t) (H t) ((tr.upTo t).HonestBlocks (H t)) a
      (2 * sp.Δ) t := by
  have hΔ := sp.toParams.hΔ
  have hga : gbar g < a := by linarith [ProtocolBlocks.lt_cutZ sp g]
  have hra : sp.ts (sp.slot (gbar g) + 1 : Nat) ≤ a := by
    apply le_trans _ hca.le
    rw [ProtocolBlocks.cutZ_eq]
    exact (AC.ts_le_iff sp).mpr (by omega)
  refine ⟨fun x hx i B ha hi y hy j ell hj ht hjt hF => ?_⟩
  rcases lt_or_ge (tr.time i) (gbar g) with hgi | hgi
  · obtain ⟨k, hkj, hak, hkt⟩ := (catch_window_at_gbar_at hrun hc ht0).relay x hx i B ha hgi y hy j
      ell hj (le_trans (by linarith) ht) hjt hF
    exact ⟨k, hkj, hak, hkt.trans (by linarith)⟩
  · have hdeadline : ∀ k ≤ j, ACTrace.deadline (tr.projAC.upTo t) y k (tr.time i) ≤ a + sp.Δ := by
      intro k _
      have h := Compose.ac_deadline_le_of_restarts (y := y) (c := k) (T := tr.projAC.upTo t)
        (a := a) (fun r _ hr => by
          obtain ⟨hrt, hr⟩ := ACTrace.upTo_restartAt.mp hr
          exact (hrestart y r (hrun.antitone hrt hy) (Compose.projAC_restartAt.mp hr) hrt).trans
            hra) (tr.time i)
      rwa [max_eq_right (show tr.time i ≤ a from hi.le)] at h
    have hdj := ((hdeadline j le_rfl).trans (by linarith)).trans ht
    obtain ⟨k, hkj, hak, hkt⟩ := (sync_window_at_reset_at (a := gbar g) hrun hs.toAC
      (AC.le_gbar g) ht0).relay x hx i B ha hgi y hy j ell hj (hdj.trans hjt) hdj hF
    exact ⟨k, hkj, hak, hkt.trans_le ((hdeadline k hkj).trans (by linarith))⟩

/-- The reset's service windows on the prefix through a read time `t ≤ b`, from the finite reset
premises. -/
theorem ResetPremisesUpTo.windows_at_reset_at {b : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {t : Time} (ht0 : 0 ≤ t) (htb : t ≤ b) :
    SyncACWindowBefore (H t) ((tr.upTo t).HonestBlocks (H t)) a t (tr.projAC.upTo t) ∧
      CatchACWindowBefore (tr.projAC.upTo t) (H t) ((tr.upTo t).HonestBlocks (H t)) a
        (2 * sp.Δ) t := by
  have hca := hp.cutZ_lt_reset_at
  have hga : g ≤ a := by linarith [AC.le_gbar g, ProtocolBlocks.lt_cutZ sp g, sp.toParams.hΔ]
  exact ⟨sync_window_at_reset_at hp.run hp.sync.toAC hga ht0,
    catch_window_at_reset_at hp.run hp.sync hp.catchUp ht0 hca
      fun y k hy hk hkt => restart_le_before_at hp hy hk (hkt.trans htb)⟩

end Consensus.Goldilocks.Healing.Growing

end
