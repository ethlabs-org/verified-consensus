module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net

/-! # A node's clock across one event

A node's clock stays between two bounds across an event if the times of the node's events lie
between them. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- One event keeps the node's clock in `[lo, hi]` when the event's time is there; a tick or
restart sets the clock, a delivery's receive duty too, after a processing that keeps it. -/
theorem time_succ {v : V} {i : Nat} {lo hi : Time}
    (hT : ∀ e, r.2.events[i]? = some e → e.node = v → lo ≤ e.time ∧ e.time ≤ hi)
    (hQ : (lo ≤ (Reads.atCut r v i).time ∧ (Reads.atCut r v i).time ≤ hi) ∨
      ∃ t, r.2.events[i]? = some (.tick v t)) :
    lo ≤ (Reads.atCut r v (i + 1)).time ∧ (Reads.atCut r v (i + 1)).time ≤ hi := by
  have hind (ht : lo ≤ evtTime r i ∧ evtTime r i ≤ hi) :=
    LogDutyInv.eventInd (ρ := r.2) (y := v) (nd₀ := r.2.stateBefore i v) (Ok := AnyObj)
      (D := DutyAt (evtTime r i)) (I := fun L _ => lo ≤ L.time ∧ L.time ≤ hi)
      { pending := fun _ _ _ => trivial
        inbox := fun _ _ _ _ _ => trivial
        step := fun s h => by cases s <;> exact h
        own := fun s _ h => by cases s <;> exact h
        start := fun t hd _ => by rw [hd t (.inr rfl)]; exact ht
        drain := fun h => h }
      ((CallLog.digestsOk_iff _ _).mpr fun _ _ _ => trivial)
  have tick {t} (he : r.2.events[i]? = some (.tick v t)) :
      let L := (CallLog.tickLog r.2 (r.2.stateBefore i v) v t).1.1.st
      lo ≤ L.time ∧ L.time ≤ hi := by
    obtain rfl : evtTime r i = t := evtTime_of_getElem he
    have ht := hT _ he rfl
    by_cases hw : r.1.awake v (evtTime r i) = true
    · exact (hind ht).tick hw (fun _ hd => duties_at (.inl hd)) ht
    · rw [CallLog.tickLog_of_asleep hw]
      exact ht
  rcases hQ with hQ | ⟨t, he⟩
  · refine CallLog.next_cut_cases (I := fun L _ => lo ≤ L.time ∧ L.time ≤ hi) hQ (fun _ => tick)
      (fun o t he => ?_) fun t he => hT _ he rfl
    obtain rfl : evtTime r i = t := evtTime_of_getElem he
    refine (hind (hT _ he rfl)).deliver (fun _ hd => duties_at (.inr hd)) ?_
    have h : (Family.process (Reads.atCut r v i) o (Model.digests r.2.hash o)).time =
        (Reads.atCut r v i).time := (time_inv _).process rfl fun _ _ => trivial
    exact h.symm ▸ hQ
  · unfold Reads.atCut
    rw [r.2.stateBefore_succ he, Run.step, Function.update_self, ← CallLog.tickLog_state]
    exact tick he

end Consensus.EpbsGoldilocks

end
