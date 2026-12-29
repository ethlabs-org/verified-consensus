module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net

/-! # The reader's clock at a read after its slot-`m` update

At the read cut `endCut u` the reader's clock is between its update tick `t_m + 6Δ` and `u`:
it ticks then, and every later event of it before the cut is in `[t_m + 6Δ, u]`. Every block of its
frame was stamped at one of its events, so the block's slot is at most the clock's slot
(`frame_block_slot_le_clock`), and a resolved split with a child in the frame is older
(`resolved_split_slot_lt`). -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A node's clock at a cut after one of its events is within the bounds of its event times from
that event on**: a tick or restart sets the clock to its time, and so does a delivery's receive duty
(`Family.atCut_time_of_sends`). -/
private theorem clock_between (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat} {lo hi : Time}
    {e : Event V (protoOf (epbsFamily ep) r.1).Object} (he : r.2.events[j]? = some e)
    (hn : e.node = y) (hjk : j < k)
    (hev : ∀ i, j ≤ i → i < k → ∀ e, r.2.events[i]? = some e → e.node = y →
      lo ≤ e.time ∧ e.time ≤ hi) :
    lo ≤ (Reads.atCut r y k).time ∧ (Reads.atCut r y k).time ≤ hi := by
  induction k, Nat.succ_le_of_lt hjk using Nat.le_induction with
  | base =>
    have hb := hev j le_rfl hjk e he hn
    change lo ≤ (Reads.atCut r y (j + 1)).time ∧ (Reads.atCut r y (j + 1)).time ≤ hi
    cases e with
    | tick w t =>
      obtain rfl : w = y := hn
      exact time_succ (hev j le_rfl hjk) (Or.inr ⟨_, he⟩)
    | deliver w o t =>
      obtain rfl : w = y := hn
      rw [Family.atCut_time_of_sends hv (Or.inr ⟨o, he⟩)]
      exact hb
    | restart w t =>
      obtain rfl : w = y := hn
      unfold Reads.atCut
      rw [r.2.stateBefore_succ he, Run.step]
      simp only [Function.update_self]
      exact hb
  | succ i hi ih =>
    exact time_succ (hev i (by omega) (by omega))
      (Or.inl (ih (by omega) fun i' h1 h2 => hev i' h1 (by omega)))

/-- **A node's clock at a later cut is at least the time of each of its earlier events.** -/
theorem clock_ge_of_event (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat}
    {e : Event V (protoOf (epbsFamily ep) r.1).Object} (he : r.2.events[j]? = some e)
    (hn : e.node = y) (hjk : j < k) :
    e.time ≤ (Reads.atCut r y k).time := by
  refine (clock_between hv he hn hjk (hi := r.2.horizon) fun i hi _ e' he' _ => ?_).1
  have := evtTime_mono hv hi (List.getElem?_eq_some_iff.mp he').1
  rw [evtTime_of_getElem he, evtTime_of_getElem he'] at this
  exact ⟨this, ((show r.2.ExecutionValid from hv).in_horizon _ (List.mem_of_getElem? he')).2⟩

end Consensus.EpbsGoldilocks

end
