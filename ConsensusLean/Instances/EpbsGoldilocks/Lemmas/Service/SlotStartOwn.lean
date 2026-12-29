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

/-! # The block calls of an ingest

The block calls that a node makes when it ingests an object are on the item of this object. -/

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
