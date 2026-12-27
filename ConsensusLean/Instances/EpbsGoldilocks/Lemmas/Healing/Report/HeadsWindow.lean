module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsSupply
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowProposerSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ProposerNodeFloorGuard
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.RegularRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallFloorWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowPendingAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowHeldCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowOlderCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WarmLockLines
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WarmWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # HEAD targets of a warm proposal in report_follow's window

Every honest HEAD of a warm proposal's slot targets the proposal
(`heads_target_proposal_of_frameWindow_warm`): `heads_target_proposal_of_carries_at` with the lock
carries of the window and the older-split readiness of `olderSplitReady_of_window`. A report above
the proposal follows (`acHealing_report_follow_of_window_warm`) from the projected FG run and the
fast-lock carry of the window (`WindowFastCarry`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- `NetService` up to `z` gives it up to any earlier `z'`. -/
private theorem netService_mono {g z z' : Time} (h : NetService r g z) (hz : z' ≤ z) :
    NetService r g z' :=
  ⟨fun x i m hx hm y j hy hc hj hd => h.message x i m hx hm y j hy hc (hj.trans hz) hd,
    fun x i B hx hB y j hy hc hj hd hF => h.block x i B hx hB y j hy hc (hj.trans hz) hd hF,
    fun x i a hx ha y j hy hc hj hd => h.signedRow x i a hx ha y j hy hc (hj.trans hz) hd⟩

/-! ## The seedless route -/

/-- **Honest HEADs of a warm proposal's slot target it.** Locks two or more slots old are below the
proposal (`olderLock_below_proposal_warm`), a fast lock of the previous slot is comparable with it
from the proposer's node floor (`proposerNodeFloorPrev_of_window`), and the prefix callbacks are
asked only at deadline casts (`heads_target_proposal_of_carries_at`,
`deadline_prefix_of_frameWindow_warm_at`). The growing FG run of the projected trace (`run`,
supplied by `fgLocalRun`) is a premise. -/
theorem heads_target_proposal_of_frameWindow_warm {g : Time} {s₀ N M : Nat}
    {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g)
    (hn : 0 < (Model.pubOf r.1).n)
    (run : Goldilocks.Growing.FGLocalRun
      (epbsAC (FGProjection.RunCuts.sp ep r.1 hn)).genesisPayload
      (FGProjection.RunCuts.honestAt r.2)
      ((FGProjection.RunCuts.runTrace r.2 hn).HonestBlocksAt (FGProjection.RunCuts.honestAt r.2))
      (FGProjection.RunCuts.runTrace r.2 hn).projFG)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hbH : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC + 4 * r.1.ΔAC * ep.k ≤ slotStart r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hwarm : s₀ + ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N) :
    HeadsTargetProposal r Q := by
  have hQN' : Q.slot ≤ N := by omega
  have hg' := (warm_start hg).1
  have hk2 := ep.two_le_k
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [r.1.ΔAC_pos])
  have hFB : ProposerNodeFloorPrev r i Q :=
    proposerNodeFloorPrev_of_window hh hW hQ (by omega) (hmono (by omega))
      (by linarith only [hmono hQN', r.1.ΔAC_pos])
  have hNext := nextSlotFastCarry_iff.mp <|
    nextSlotFastCarry_of_window_warm_nodeFloor hh hnet hg' le_rfl hQ hwarm hQN hFB
      (windowLockLine_of_window_warm hh hnet hbH hW hg' hQ hQN hwarm)
  have hX1 l n hw (hheld : l.fast = false → _) a j ha hjz hs :=
    (writtenAnyHeld_carry_warm hh hnet hbH hW hg l n
      ⟨hw, fun hf => heldLock_iff.mpr (hheld hf)⟩ a j ha hjz hs).2
  exact heads_target_proposal_of_carries_at hh hnet hW hg hQ hwarm hQN
    (olderSlowCarry_iff.mpr fun v n hn hvn hnt l hl _ hk h2 =>
      olderLock_below_proposal_warm hh hnet hbH hW hg hQ hwarm hQN' hn hvn hnt hl hk h2)
    (fastLocksComparable_iff.mpr fun v n hn hvn hnt l hl hf hk => by
      have hlt := lock_slot_lt_of_cut hh.clean.1 hn hnt hl
      by_cases h1 : l.slot + 1 = Q.slot
      · exact hNext v n hn hvn hnt l hl hf h1
      · exact nodesComparable_iff.mpr (Or.inr
          (olderLock_below_proposal_warm hh hnet hbH hW hg hQ hwarm hQN' hn hvn hnt hl hk
            (by omega))))
    (deadlinePrefixCallbacksAt_iff.mpr fun k hk y j q h hq hqh hhs hy ht p hp hpk A ap aq dp dq hA
      hCS hpd hqd hFrame hBound hQu hQV hReady =>
      deadline_prefix_of_frameWindow_warm_at hh hn run hnet hbH hg' hX1 hQ hk hQN' hwarm hq hqh hhs
        hy ht hp hpk hA hCS hpd hqd hFrame hBound hQu hQV hReady)
    (olderSplitReady_of_window hh hnet hbH hg' hQ hwarm hQN)

/-- **Main's healing report input**: `acHealing_report_follow` with the HEAD targets from
`heads_target_proposal_of_frameWindow_warm`. The projected FG run of a clean run (`run`) is a
premise; `fgLocalRun` supplies it. -/
theorem acHealing_report_follow_of_window_warm
    (run : ∀ (r : (epbsSystem ep V).Run) (hn : 0 < (Model.pubOf r.1).n), CleanRun r →
      Goldilocks.Growing.FGLocalRun
        (epbsAC (FGProjection.RunCuts.sp ep r.1 hn)).genesisPayload
        (FGProjection.RunCuts.honestAt r.2)
        ((FGProjection.RunCuts.runTrace r.2 hn).HonestBlocksAt
          (FGProjection.RunCuts.honestAt r.2))
        (FGProjection.RunCuts.runTrace r.2 hn).projFG)
    (windowFastCarry_of_window_warm : ∀ (r : (epbsSystem ep V).Run) g b s₀ N M top J,
      WindowFastCarry r g b s₀ N M top J) :
    ∀ (r : (epbsSystem ep V).Run) g b, RunHealthy r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC + 4 * r.1.ΔAC * ep.k ≤ slotStart r s₀ →
      slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D :=
  acHealing_report_follow (fun r _ _ hh hnet _ hb _ _ _ _ _ hW hg hNb _ Q hQ hwarm hQN =>
    have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨r.2.key Q.proposer⟩
    heads_target_proposal_of_frameWindow_warm hh hn (run r hn hh.1)
      (netService_mono hnet hNb) (hNb.trans hb) hW hg hQ hwarm hQN)
    windowFastCarry_of_window_warm

end Consensus.EpbsGoldilocks

end
