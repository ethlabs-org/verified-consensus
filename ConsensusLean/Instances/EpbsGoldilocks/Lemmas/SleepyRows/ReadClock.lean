module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads

/-! # The reader's clock at a read after its slot-`m` update

At the read cut `endCut u` the reader's clock is between its update tick `t_m + 6Δ` and `u`:
it ticks then, and every later event of it before the cut is in `[t_m + 6Δ, u]`. The helpers
are those of `Healthy/OptimisticReads` (`time_succ`), private there. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A node's clock at a later cut is at least the time of each of its earlier events**: a
tick or restart sets the clock to its time, a delivery's receive duty too
(`Family.atCut_time_of_sends`), and later events of the node are not earlier. -/
theorem clock_ge_of_event (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat}
    {e : Event V (protoOf (epbsFamily ep) r.1).Object} (he : r.2.events[j]? = some e)
    (hn : e.node = y) (hjk : j < k) :
    e.time ≤ (Reads.atCut r y k).time := by
  have hev : r.2.ExecutionValid := hv
  have hH : e.time ≤ r.2.horizon := (hev.in_horizon _ (List.mem_of_getElem? he)).2
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hbase : e.time ≤ (Reads.atCut r y (j + 1)).time ∧
      (Reads.atCut r y (j + 1)).time ≤ r.2.horizon := by
    cases e with
    | tick w t =>
      change w = y at hn
      subst hn
      exact time_succ (fun e' he' _ => by
        rw [he] at he'; cases he'; exact ⟨le_rfl, hH⟩) (Or.inr ⟨_, he⟩)
    | deliver w o t =>
      change w = y at hn
      subst hn
      rw [Family.atCut_time_of_sends hv (Or.inr ⟨o, he⟩)]
      exact ⟨le_rfl, hH⟩
    | restart w t =>
      change w = y at hn
      subst hn
      unfold Reads.atCut
      rw [r.2.stateBefore_succ he, Run.step, Function.update_self]
      exact ⟨le_rfl, hH⟩
  have key : ∀ i, j + 1 ≤ i → i ≤ k →
      e.time ≤ (Reads.atCut r y i).time ∧ (Reads.atCut r y i).time ≤ r.2.horizon := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ i hi ih =>
      intro hik
      refine time_succ (fun e' he' _ => ?_) (Or.inl (ih (by omega)))
      have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he').1
      have := evtTime_mono hv (show j ≤ i by omega) hil
      rw [evtTime_of_getElem he, evtTime_of_getElem he'] at this
      exact ⟨this, (hev.in_horizon _ (List.mem_of_getElem? he')).2⟩
  exact (key k (Nat.succ_le_of_lt hjk) le_rfl).1

/-- **The reader's clock at any cut after its slot-`m` update tick** is in `[t_m + 6Δ, u]` when
each of its events between the tick and the cut is at most `u`. -/
theorem readClock_at (hv : (epbsSystem ep V).Valid r) {y : V} {g m k : Nat} {u : Time}
    (hk : r.2.events[g]? = some (.tick y (updateTime r m))) (hgk : g < k)
    (hdu : updateTime r m ≤ u)
    (hev : ∀ j, g < j → j < k → ∀ e, r.2.events[j]? = some e → e.node = y → e.time ≤ u) :
    updateTime r m ≤ (Reads.atCut r y k).time ∧ (Reads.atCut r y k).time ≤ u := by
  have hgt : evtTime r g = updateTime r m := evtTime_of_getElem hk
  have hbase : updateTime r m ≤ (Reads.atCut r y (g + 1)).time ∧
      (Reads.atCut r y (g + 1)).time ≤ u :=
    time_succ (fun e he _ => by
      rw [hk] at he; cases he; exact ⟨le_rfl, hdu⟩) (Or.inr ⟨_, hk⟩)
  have key : ∀ i, g + 1 ≤ i → i ≤ k →
      updateTime r m ≤ (Reads.atCut r y i).time ∧ (Reads.atCut r y i).time ≤ u := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ j hj ih =>
      intro hjk
      refine time_succ (fun e he hn => ?_) (Or.inl (ih (by omega)))
      have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      rw [← evtTime_of_getElem he]
      exact ⟨hgt ▸ evtTime_mono hv (by omega) hjl,
        evtTime_of_getElem he ▸ hev j (by omega) (by omega) e he hn⟩
  exact key k (Nat.succ_le_of_lt hgk) le_rfl

/-- **The reader's clock at a read after its slot-`m` update is in `[t_m + 6Δ, u]`**, hence in
the read window `[t_m + 6Δ, t_m + 10Δ)`. -/
theorem readClock (hv : (epbsSystem ep V).Valid r) {y : V} {g m : Nat} {u : Time}
    (hk : r.2.events[g]? = some (.tick y (updateTime r m)))
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC) :
    updateTime r m ≤ (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).time ∧
      (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).time <
        updateTime r m + 4 * r.1.ΔAC := by
  have hgl : g < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hgt : evtTime r g = updateTime r m := evtTime_of_getElem hk
  have hgK : g < ((epbsSystem ep V).trace r).endCut u := event_lt_endCut hgl (hgt ▸ hdu)
  have hbase : updateTime r m ≤ (Reads.atCut r y (g + 1)).time ∧
      (Reads.atCut r y (g + 1)).time ≤ u :=
    time_succ (fun e he _ => by
      rw [hk] at he; cases he; exact ⟨le_rfl, hdu⟩) (Or.inr ⟨_, hk⟩)
  have key : ∀ i, g + 1 ≤ i → i ≤ ((epbsSystem ep V).trace r).endCut u →
      updateTime r m ≤ (Reads.atCut r y i).time ∧ (Reads.atCut r y i).time ≤ u := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ j hj ih =>
      intro hju
      refine time_succ (fun e he _ => ?_) (Or.inl (ih (by omega)))
      have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      rw [← evtTime_of_getElem he]
      exact ⟨hgt ▸ evtTime_mono hv (by omega) hjl,
        evtTime_le_of_lt_endCut' hv (by omega)⟩
  obtain ⟨h1, h2⟩ := key _ (Nat.succ_le_of_lt hgK) le_rfl
  exact ⟨h1, lt_of_le_of_lt h2 hud⟩

end Consensus.EpbsGoldilocks

end
