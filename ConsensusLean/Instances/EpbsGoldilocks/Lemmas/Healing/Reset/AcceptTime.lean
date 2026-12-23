module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Engine
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

public section

/-! # Blocks are accepted no earlier than their slot

`on_block` ignores a block of a future slot. Every handler that can accept a block runs at
the node's clock, and the clock of an engine event is the event's time. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Family Wire Model

theorem foldLog_cons {α β γ : Type} (f : β → α → β × List γ) (b : β) (x : α)
    (xs : List α) :
    CallLog.foldLog f b (x :: xs) =
      ((CallLog.foldLog f (f b x).1 xs).1, (f b x).2 ++ (CallLog.foldLog f (f b x).1 xs).2) := by
  conv_lhs => unfold CallLog.foldLog
  rw [List.foldl_cons]
  exact CallLog.foldl_log_acc f xs _ _

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **An accepted block is not from the future**: the slot of a block accepted at an event
starts at or before the event's time. -/
theorem slotStart_le_of_accept (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {B : Beacon (Fintype.card V)} (h : AcceptAt r y i B) :
    4 * r.1.ΔAC * B.slot ≤ evtTime r i := by
  obtain ⟨hi, e, he, hc⟩ := h
  have hs : B.slot ≤ (Family.params (Reads.atCut r y i)).toParams.slotOf (evtTime r i) := by
    rcases CallLog.eventLog_entry hv y i e he with h | ⟨st, rfl⟩
    · cases h with
      | fgBlock g A t C acc ht hB => cases hc; exact ht ▸ hB
      | _ => cases hc
    · cases hc
  have ht0 : 0 ≤ evtTime r i :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono 0 (i + 1)
      (Nat.zero_le _) hi
  let P := (Family.params (Reads.atCut r y i)).toParams
  have hspec : P.slotTime (P.slotOf (evtTime r i)) ≤ evtTime r i :=
    Nat.findGreatest_spec (P := fun s => P.slotTime s ≤ evtTime r i) (Nat.zero_le _)
      (by rw [P.slotTime_zero]; exact ht0)
  exact (P.slotTime_strictMono.monotone hs).trans hspec

/-- A block held in a store of an event, other than genesis, has a slot that starts at or
before that event's time. -/
theorem slotStart_le_of_held (hv : (epbsSystem ep V).Valid r) {y : V} {k p : Nat}
    (hk : k < r.2.events.length) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (fgBeforeCall r y k p).tree) : 4 * r.1.ΔAC * B.slot ≤ evtTime r k := by
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have ht0 : 0 ≤ evtTime r k := laws.cutTime_mono 0 (k + 1) (Nat.zero_le _) hk
  rcases held_atCut_source (r := r) y (k + 1) ((fgBeforeCall_tree_bounds (r := r) y k p).2 hB) with
    hg | ⟨k₀, hk₀, ha⟩
  · rw [hg]
    have h0 : ((Family.params (Reads.atCut r y (k + 1))).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y (k + 1)))).genesisPayload).slot = 0 := rfl
    rw [h0]
    simpa using ht0
  · exact (slotStart_le_of_accept hv ha).trans (laws.cutTime_mono (k₀ + 1) (k + 1) hk₀ hk)

end Consensus.EpbsGoldilocks

end
