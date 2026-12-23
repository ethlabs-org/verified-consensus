module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedReader
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.Effective
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHigherReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing
open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

/-- After the restored gate, all selected record writes and floors are compatible
with the protected prefix, including results vetoed by the lock rule. -/
theorem record_interval_at_with (hinv : ∀ i, OutageLockInvWith D i)
    {y : Fin sp.n} {i j : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (hjt : ∀ k < j, tr.time k ≤ t) (hy : y ∈ H t)
    (hi : sp.ts D.r + 6 * sp.Δ ≤ tr.time i) :
    Obligations.Growing.EffectiveRecordIntervalAt tr H y i j D.P := by
  have hΔ := sp.toParams.hΔ
  apply Generic.selected_effective_record_interval_of_candidates_at
    (Generic.selected_source_calls_of_signing D.hrun.toLocalRun D.signingSources)
    D.hrun.toLocalRun D.acRun.localRun ht0 hth hjt hy
  · intro q hiq hqj C s CV hC
    have hyq := D.hrun.antitone (hjt q hqj) hy
    rcases hC with hR | hO
    · obtain ⟨ell, hu, _, _⟩ := id hR
      have htime : tr.time q = sp.ts s + 6 * sp.Δ := hu.2.2.1
      have hrs : D.r ≤ s := le_of_not_gt fun h => by
        have hle := ts_le_ts (sp := sp) (show s + 1 ≤ D.r from h)
        rw [AC.ts_succ] at hle
        linarith [D.hrun.time_mono hiq]
      exact ((hinv (q + 1)).results y q (by omega) hyq s C CV hR (Or.inr hrs)).symm
    · have hfl : AC.FastLockAt tr.projAC y q s C CV := Or.inr hO
      refine (fastLock_compatible_at_with D (hinv (q + 1)).toOutageVoteInvWith hyq hfl
        (fun v hv hvH => ?_) fun hs => D.hzc _ (by
          linarith [fastLockAt_time_le_with D hfl, ts_le_ts (sp := sp) hs])
          ⟨y, q, hyq, fastLockAt_isCall_with hfl, le_rfl⟩).symm
      obtain ⟨k, hk, h⟩ := fastLock_honest_vote_at_with D hyq hfl hv hvH
      exact ⟨k, by omega, h⟩
  · exact fun q _ hqj => ((hinv (q + 1)).caches y (q + 1) t le_rfl ht0 hth
      (fun k hk => hjt k (by omega)) hy).1

/-- A restored result establishes a retained effective record, even when vetoed
by a compatible live lock. -/
theorem record_above_from_at_with (hinv : ∀ i, OutageLockInvWith D i)
    {w : Fin sp.n} {c m : Nat}
    {ell : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC w c m ell) {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hR : AC.ResultAt tr.projAC w c m C CV) (hrm : D.r ≤ m)
    (hPC : Anc (tr.HonestBlocksAt H) D.P C)
    {i : Nat} {t : Time} (hci : c < i) (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    (hit : ∀ k < i, tr.time k ≤ t) (hw : w ∈ H t) :
    Anc (tr.HonestBlocksAt H) D.P ((AC.lookup (Node.frame (tr.state w i))
      (tr.state w i).ac.latestConfirmed).getD (tr.state w i).fg.F) := by
  have hm := D.hrun.time_mono
  have hct := hit c hci
  have hwc := D.hrun.antitone hct hw
  have hc0 := D.hrun.time_nonneg c
  have before : ∀ k < c, tr.time k ≤ tr.time c := fun k hk => hm hk.le
  have hr := (D.acRun.upTo hc0).localRun
  have hu' := (AC.upTo_updateAt hm).mpr ⟨le_rfl, hu⟩
  have hframe := SleepyKernel.frame_of_projAC_at D.hrun hwc hu.1
  obtain ⟨hΦ, hΦU⟩ := SleepyKernel.frameIn_at D.hrun D.acRun hwc hu.1
  have hst := Trace.upTo_state tr.projAC w before
  have hst' := hst.trans (SleepyKernel.projAC_state_at D.hrun hwc)
  obtain ⟨ellR, huR, hCR, _⟩ := id hR
  obtain rfl : ellR = ell := Option.some.inj (huR.1.2.symm.trans hu.1.2)
  have hCt : C ∈ ellR.frame.tree := (AC.deepest_mem hCR).1.1
  have hpost : Anc (tr.HonestBlocksAt H) D.P
      ((AC.lookup ellR.frame ((tr.projAC.upTo (tr.time c)).post c).latestConfirmed).getD
        ellR.frame.F) := by
    by_cases hnv : AC.conflictsWithLock sp ((tr.projAC.upTo (tr.time c)).state w c).locks
        ellR.frame (tr.time c) C
    · obtain ⟨L, hL, hCL⟩ := AC.exists_of_conflictsWithLock hnv
      have hPL := Obligations.cover_of_veto D.coherent hPC
        ((hinv c).liveLockBlocks_compatible_with le_rfl hc0 (hct.trans hth) before hwc
          (tr.time c) .refl L (by simpa only [hst', hframe] using hL))
        fun h => hCL (h.imp
          (ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hCt · hL.1)
          (ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hL.1 · hCt))
      have hInv := lockInv_state_by_with D hc0 (hct.trans hth) before hwc
      rw [← hframe, ← hst'] at hInv
      obtain ⟨E, hE, hEr, hLE⟩ := hInv.liveBlock_anc D.coherent hΦ hΦU hL
      rw [Obligations.post_of_update hr hwc hu',
        AC.updateConfirmation_latestConfirmed_of_veto
          (t := (tr.projAC.upTo (tr.time c)).time c) (hst ▸ hCR) hnv, ← hEr,
        AC.lookup_of_mem hΦ hE]
      exact hPL.trans (hLE.mono hΦU)
    · exact hPC.trans ((Obligations.effective_record_after_update hr hwc hu'
        ((AC.upTo_resultAt hm).mpr ⟨le_rfl, hR⟩) hnv).mono hΦU)
  rw [Trace.upTo_post] at hpost
  apply Generic.selected_effective_record_of_interval_at D.geometry D.coherent ht0 hth hit hw
    (Nat.succ_le_of_lt hci) (record_interval_at_with D hinv ht0 hth hit hw ?_)
    (Generic.selected_effective_record_after_ac_call_at D.hrun.toLocalRun hwc hu.1 hpost)
  linarith [hm (Nat.le_succ c), ts_le_ts (sp := sp) hrm,
    show tr.time c = sp.ts m + 6 * sp.Δ from hu.2.2.1]

end Consensus.Goldilocks.Compose.Growing

end
