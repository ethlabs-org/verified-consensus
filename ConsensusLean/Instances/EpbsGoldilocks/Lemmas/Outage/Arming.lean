module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.CallSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgAdmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.CallLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Head
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.SameState
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Replay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ETime)

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- At an actual tick, a closed awake interval rules out every restart after
its lower endpoint; a restart exactly at that endpoint is allowed. -/
theorem restart_le_of_awake_tick (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {a t : Time} (he : r.2.events[i]? = some (.tick y t)) (haw : r.2.point.AwakeOnClosed y a t) :
    (Reads.atCut r y i).node.ac.restartTime ≤ (a : WithBot Time) := by
  rcases restartTime_atCut (r := r) y i with h | ⟨k, hk, u, hrestart, h⟩
  · exact h ▸ bot_le
  rw [h, WithBot.coe_le_coe]
  have hut := evtTime_mono hv hk.le (List.getElem?_eq_some_iff.mp he).1
  rw [evtTime_of_getElem hrestart, evtTime_of_getElem he] at hut
  by_contra! hau
  have hpred : a ≤ u - 1 := by unfold Time at *; omega
  have hwake := (hv.restart_at_wake y u (List.mem_of_getElem? hrestart)).2.2
  change r.2.point.env.awake y (u - 1) = false at hwake
  rw [haw (u - 1) hpred ((sub_le_self _ (by decide)).trans hut)] at hwake
  cases hwake

open Classical in
/-- The first logged call of an awake tick is the tick duty, before proposal,
receive, or retry can update its saved rows or locks. -/
theorem eventLog_tick_first {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (y : V) (i : Nat) (t : Time)
    (he : r.2.events[i]? = some (.tick y t)) (haw : r.1.awake y t)
    (hsel : r.2.ownKey y ∈ r.2.sel .localDuty) :
    let nd := r.2.stateBefore i y
    let P := Model.protoOf (epbsFamily ep) r.1
    let L := P.clock nd.st t (Model.mempool r.2.inbox y t)
    let f := Goldilocks.Node.frame L.node
    let z := (epbsAC (Family.params L)).onTick L.key L.node.ac f t
    (eventLog r y i).head? = some ⟨.duty (.tick t), .ac ⟨.tick, f, z.2⟩, L.node.ac, z.1⟩ := by
  have fold {α β γ : Type} (f : β → α → β × List γ) (xs : List α) (b : β) (l : List γ) :
      ∃ tail, (xs.foldl (fun (u : β × List γ) a =>
        let w := f u.1 a; (w.1, u.2 ++ w.2)) (b, l)).2 = l ++ tail := by
    induction xs generalizing b l with
    | nil => exact ⟨[], (List.append_nil _).symm⟩
    | cons a xs ih =>
      obtain ⟨tail, htail⟩ := ih (f b a).1 (l ++ (f b a).2)
      exact ⟨(f b a).2 ++ tail, htail.trans (List.append_assoc _ _ _)⟩
  dsimp only
  simp only [eventLog, he, eq_self, ite_true, CallLog.tickLog, ite_eq_left haw]
  let P := Model.protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore i y
  let start : CallLog.EngineNode ep r.1 :=
    ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
  obtain ⟨ds, hds⟩ : ∃ ds, P.duties t = .tick t :: ds := ⟨_, rfl⟩
  change (Model.protoOf (epbsFamily ep) r.1).duties t = _ at hds
  let f := fun (r₀ : CallLog.EngineNode ep r.1 × List P.Object) d =>
    let u := CallLog.dutyStepLog r.2 y r₀.1 d
    ((u.1.1, r₀.2 ++ u.1.2), u.2)
  generalize hsuffix : (CallLog.releaseAllLog r.2 y none _ _).2 = suffix
  change ((CallLog.foldLog f (start, []) ((Model.protoOf (epbsFamily ep) r.1).duties t)).2 ++
    suffix).head? = _
  rw [hds]
  unfold CallLog.foldLog
  rw (config := { transparency := .default }) [List.foldl_cons]
  obtain ⟨tail, htail⟩ := fold f ds (f (start, []) (.tick t)).1
    ([] ++ (f (start, []) (.tick t)).2)
  rw (config := { transparency := .default }) [htail]
  have hr : (Model.protoOf (epbsFamily ep) r.1).role (.tick t) = .localDuty := rfl
  simp [f, start, CallLog.dutyStepLog, hr, hsel, CallLog.actLog,
    Goldilocks.Node.acCall, Goldilocks.ACInterface.step, CallLog.entries]
  rfl

end Consensus.EpbsGoldilocks

end
