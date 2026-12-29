module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Pending
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Tick
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # At a slot-start tick, every block of the slot is the node's own proposal

At node `w`'s tick at the start of slot `s + 1`, nothing delivered is ingested: deliveries run in
their own events and leave the inbox empty. The tick ingests only the node's own records and the
retries of queued items. Items queued at earlier events were of slot at most `s` then (an item of
a later slot is ignored on receipt), and only the own proposal is an item among the own records.
So every block call of the tick is on a block of slot at most `s`, or is the own block call of the
propose duty (`slotStart_calls`), and every block of slot `s + 1` in the node's tree after the tick
is its proposal at the tick (`slotStart_block_own`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

namespace CallLog

variable {ep : EpbsParams} {p : Model.Public}

/-- The block calls of an ingest are on its object's item. -/
theorem ingestLog_block_item (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n) {e}
    (he : e ∈ (ingestLog L o ds origin).2) {D : Beacon p.n} {acc : Bool}
    (hc : e.cut = .fg (.block D acc)) : ∃ i, o.msg = .item i ∧ D.slot = i.slot := by
  classical
  cases hm : o.msg with
  | item i =>
    obtain ⟨dg, k, s, -, -, hB, -⟩ := ingestLog_block L o ds origin hm he hc
    exact ⟨i, rfl, by rw [hB]; rfl⟩
  | data b =>
    exfalso
    unfold ingestLog at he
    split_ifs at he <;> (try simp at he)
    simp only [hm] at he
    cases b with
    | ac m =>
      dsimp only at he
      split_ifs at he
      all_goals first
        | exact (List.not_mem_nil he).elim
        | (obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
           simp only at hc
           subst hc
           simp [Goldilocks.Node.onMessage, Goldilocks.Node.acCall] at hx)
    | fg a =>
      dsimp only at he
      split_ifs at he
      all_goals first
        | exact (List.not_mem_nil he).elim
        | (obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
           simp only at hc
           subst hc
           simp [Goldilocks.Node.onAttestation] at hx)
    | _ => exact (List.not_mem_nil he).elim

end CallLog

end Consensus.EpbsGoldilocks

end
