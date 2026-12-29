module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

/-! # A signing duty is logged

If the `.attest` duty of a tick signs an attestation, then the log has this signing at the tick. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {g : Time} {h : Nat}

open Goldilocks Model Family FGProjection in
/-- An `.attest` duty that signs `a` in a tick is logged as a signing at the tick. -/
theorem signAt_of_attestsAt {v j t} {a : FG.Att (Fintype.card V)}
    (he : r.2.events[j]? = some (.tick v t)) (hawake : r.1.awake v t = true)
    (hsel : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role .attest)) {pre post}
    (hsplit : (protoOf (epbsFamily ep) r.1).duties t = pre ++ .attest :: post)
    (hatt : Calls.AttestsAt (r.2.runDuties v
      ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j v).st t (mempool r.2.inbox v t),
        (r.2.stateBefore j v).seen⟩ pre).1.st a) : SignAt r v j a := by
  let P := protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore j v
  let start : CallLog.EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  let mid := (CallLog.runDutiesLog r.2 v start pre).1.1
  have hmid : Calls.AttestsAt mid.st a := by
    exact (congrArg (fun x => x.1.st) (CallLog.runDutiesLog_state r.2 v start pre)).symm ▸ hatt
  obtain ⟨hp, B, Λ, hB, hsign⟩ := Calls.attestsAt_iff.mp hmid
  let e : LogEntry (params mid.st) := ⟨.duty .attest, .fg (.attest B (some a)),
    (Node.acToFG mid.st.node mid.st.time).1.ac, (Node.acToFG mid.st.node mid.st.time).1.ac⟩
  have hact : e ∈ (CallLog.actLog mid.st .attest).2 := by
    classical
    simp only [CallLog.actLog, hp, hB, hsign]
    exact List.mem_append_right _ List.mem_cons_self
  have hduty : e ∈ (CallLog.dutyStepLog r.2 v mid .attest).2 := by
    simp only [CallLog.dutyStepLog, hsel, ↓reduceIte]
    exact List.mem_append_left _ hact
  have hlog : e ∈ (CallLog.runDutiesLog r.2 v start (P.duties t)).2 := by
    change P.duties t = pre ++ .attest :: post at hsplit
    rw [hsplit]
    exact CallLog.mem_foldLog_middle _ _ _ _ _ hduty
  refine ⟨B, (List.getElem?_eq_some_iff.mp he).1, e, ?_, rfl⟩
  simp only [eventLog, he, CallLog.tickLog, hawake, ↓reduceIte]
  exact List.mem_append_left _ hlog

namespace ResetBound

variable {b : Time}

end ResetBound

end Consensus.EpbsGoldilocks

end
