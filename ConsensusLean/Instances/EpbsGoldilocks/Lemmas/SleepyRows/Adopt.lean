module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Head
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.SameState
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Replay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds

/-! # A regular update adopts the block of the start

In a run that is sleepy from a start, let a reader be ready at `u`, at most four delays after its
update tick of a slot `m` at or after the start's (`t_m + 6Δ`). Then every read of it between the
tick and `u` covers the block of the start (`start_le_read_of_window`):

* every honest HEAD from the slot of the start on extends that block (`start_le_vote`), and every
  node confirmed from the start on is compatible with it (`SleepyFrom.compatible`);
* the reader's finalized block at the read is at or below such a node (`finalized_atCut`), so it is
  comparable with the block of the start, and covers that block if it is above;
* otherwise the update reads a strict honest majority above the block, so its result is above it
  (`ReadyUpdate.confirms_above`, stock `update_confirms_extended_from`). The result is not vetoed
  (`regular_not_vetoed`), so it is recorded (`tick_regular`), and later confirmations only move the
  record along the same line (`recordOrF_mono_of_compat`);
* the read's score view covers the block (`UpdateWindow.cover`), so the block is at or below the
  output head (`WalkTarget.head_of_cover`), and hence the confirmed read. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

variable {r : (epbsSystem ep V).Run} {st : Start}

/-- **A reader ready within four delays after an update time ticks there and has joined.** -/
theorem update_tick (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time} {m : Nat}
    (hy : ReadyRead ep r y u) (hdu : updateTime r m ≤ u)
    (hud : u ≤ updateTime r m + 4 * r.1.ΔAC) :
    ∃ k, r.2.events[k]? = some (.tick y (updateTime r m)) ∧
      AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
        (updateTime r m) := by
  have hΔ := r.1.ΔAC_pos
  let d := updateTime r m
  have hd0 : 0 ≤ d := by unfold d updateTime; positivity
  have hc := twelve_le_cDur (r := r)
  have hawake : r.1.awake y d = true := hy.2.2.2 d (max_le hd0 (by linarith)) hdu
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total y d hd0 (hdu.trans hy.2.1) (honestAt_of_le hdu hy.2.2.1) hawake)
  refine ⟨k, hk, ?_⟩
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  change (Reads.atCut r y k).node.ac.restartTime ≤ (((Family.params (Reads.atCut r y k)).ts
    (((Family.params (Reads.atCut r y k)).slot d : Nat) - 1 : Int) : Time) : WithBot Time)
  rw [slot_updateTime]
  refine (ready_restartTime hv hy hkl.le ((cutTime_le hv (Nat.le_succ k) hkl).trans
    ((time_of_tick hk).trans_le hdu))).trans (WithBot.coe_le_coe.mpr (max_le ?_ ?_))
  · change (0 : Int) ≤ 4 * r.1.ΔAC * (((m + 1 : Nat) : Int) - 1)
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact mul_nonneg (by linarith [r.1.ΔAC_pos]) (Int.natCast_nonneg m)
  · change u - 12 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (((m + 1 : Nat) : Int) - 1)
    unfold updateTime at hud
    push_cast; linarith

end Consensus.EpbsGoldilocks

end
