module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.AttestationReceipt
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSignSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedActions
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEnvelope
import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.GenericPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep

public section

/-! # Local signed-row admission

Immediate signing and delayed held-row flushing both produce real admission
cuts. The indexed bridge retains the admission clock for deadline transport.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- A released fresh signature is locally admitted by the same update. -/
theorem updateAdmissions_signed (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {B : Blk sp} {a : FG.Att sp.n}
    {record : FG.Record}
    (htarget : ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame
      st.envelope.now).2 = some B)
    (hsign : st.node.fg.toStore.attest st.node.record st.envelope.self B =
      some (a, record))
    (hrelease : release st.envelope.self st.envelope.now = true) :
    .fg (.attestation a) ∈ updateAdmissions release st := by
  rw [updateAdmissions_eq]
  dsimp only
  change (AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now).2 =
    some B at htarget
  simp only [htarget, hsign, hrelease, ↓reduceIte, List.mem_singleton]

/-- Successful poll signatures belong to the poll state's own key. -/
theorem pollCuts_signed_val (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {B : Blk sp} {a : FG.Att sp.n}
    (hc : .fg (.attest B (some a)) ∈ pollCuts release st) :
    a.val = st.envelope.self := by
  obtain ⟨_, hsign⟩ := pollCuts_signed_origin release st hc
  obtain ⟨_, record, hsig⟩ := updateCuts_signed_origin _ hsign
  have hv := (FG.Record.createAtt_some (by
    simpa only [Goldilocks.Store.attest] using hsig)).1
  have hi := congrArg Prod.fst (afterFlush_identity release st)
  exact hv.trans hi

/-- Delayed rows are admitted when a ticked poll flushes the held queue. -/
theorem pollCuts_held_attestation (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {a : FG.Att sp.n}
    (ha : a ∈ st.envelope.held)
    (hrelease : release st.envelope.self st.envelope.now = true)
    (hticked : st.envelope.ticked = true) :
    .fg (.attestation a) ∈ pollCuts release st := by
  simp only [pollCuts_eq, hrelease, hticked, Bool.and_self, ↓reduceIte]
  apply List.mem_append_left
  have mem_admission (as : List (FG.Att sp.n)) (ha : a ∈ as) :
      Cut.fg (A := goldilocksNode sp) (.attestation a) ∈ admissionCuts as := by
    induction as with
    | nil => cases ha
    | cons b as ih =>
      rw [admissionCuts_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ha)
  exact mem_admission _ ha

/-- An attestation in the prepared queue is either an older pending row or
is locally admitted by this poll's source update. -/
theorem pollPrepared_attestation_origin (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (a : FG.Att sp.n)
    (hm : .att (encodeAtt a) ∈ (pollPrepared release st).envelope.outbox) :
    .att (encodeAtt a) ∈ st.envelope.outbox ∨
      .fg (.attestation a) ∈ pollCuts release st := by
  by_cases hold : .att (encodeAtt a) ∈ st.envelope.outbox
  · exact Or.inl hold
  · apply Or.inr
    rw [pollPrepared_eq] at hm
    dsimp only at hm
    by_cases hd : (pollAdmitted release st).envelope.fgDue = true
    · rw [ite_eq_left hd] at hm
      obtain ⟨B, record, htarget, hsign, hrelease⟩ :=
        fgUpdate_att_outbox_origin release _ (by rwa [pollAdmitted_outbox]) hm
      have heq : afterFlush release st = pollAdmitted release st := by
        rw [afterFlush_eq, pollAdmitted_eq]
      rw [pollCuts_eq]
      apply List.mem_append_right
      rw [heq, ite_eq_left hd]
      exact List.mem_append_right _ (updateAdmissions_signed release _ htarget hsign hrelease)
    · rw [ite_eq_right hd, pollAdmitted_outbox] at hm
      exact (hold hm).elim

/-- A poll's emitted row is either an older pending row or is locally
admitted now. An older publication is not falsely assigned a new admission. -/
theorem pollBatch_attestation_admission_origin (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t : Time) (a : FG.Att sp.n)
    (hemit : (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2) :
    .att (encodeAtt a) ∈ st.envelope.outbox ∨
      .fg (.attestation a) ∈ pollCuts release st := by
  rcases pollBatch_att_origin release st t a hemit with hhead | ⟨hflush, hheld⟩
  · exact pollPrepared_attestation_origin release st a (List.mem_of_head? hhead)
  · have h : release st.envelope.self st.envelope.now = true ∧
        st.envelope.ticked = true := by simpa only [Bool.and_eq_true] using hflush
    exact Or.inr (pollCuts_held_attestation release st hheld h.1 h.2)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- Every scheduled duty prefix retains the exact signer and handler clock. -/
theorem runDuties_identity (v : V)
    (nd : Model.Node
        (dynastyProto S epochOf E)) ds :
    let post := (rho.runDuties v nd ds).1.st.1 hn
    (post.envelope.self, post.envelope.now) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now) :=
  runDuties_envelope_identity S epochOf rho hn v nd ds

/-- An arbitrary projected signing witness identifies the actual engine
tick and the precise scheduled poll prefix which produced the signature. -/
theorem projectedTrace_sign_poll_origin (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).SignAt y k a) :
    ∃ i t pre post n B,
      rho.events[i]? = some (.tick (rho.key y) t) ∧
      (projectedTrace S epochOf rho hn).time k = t ∧
      (dynastyProto S epochOf E).duties t =
        pre ++ .poll n :: post ∧
      y ∈ rho.sel .poll ∧
      .fg (.attest B (some a)) ∈ pollCuts (S.release (pubOf E))
        ((rho.runDuties (rho.key y)
          ⟨(dynastyProto S epochOf E).clock
            (rho.stateBefore i (rho.key y)).st t (Model.mempool rho.inbox (rho.key y) t),
            (rho.stateBefore i (rho.key y)).seen⟩ pre).1.st.1 hn) := by
  obtain ⟨B, hc⟩ := hc
  obtain ⟨i, t, he, ht, hm⟩ := nativeTrace_sign_tick S epochOf rho hn hv
    ((projectedTrace_callAt S epochOf rho hn _ _ _).mp hc)
  obtain ⟨pre, post, n, hds, hsel, hpoll⟩ := tick_signed_poll_origin S epochOf rho hn he hm
  refine ⟨i, t, pre, post, n, B, he, ?_, hds, ?_, hpoll⟩
  · rw [projectedTrace_time]; exact ht
  · change rho.key.symm (rho.key y) ∈ rho.sel .poll at hsel
    simpa only [rho.key.symm_apply_apply] using hsel

/-- Local admission supplies the same indexed processing contract as receipt.
It does not replace a self-release by a fictitious network delivery. -/
theorem timed_attestation_processAt {v : V} {i : Nat}
    {e : Model.Event V
        (dynastyProto S epochOf E).Object}
    (he : rho.events[i]? = some e) (hv : e.node = v)
    {a : FG.Att (Fintype.card V)} {t : Time}
    (hm : (t, .fg (.attestation a)) ∈ timedCutsAt S epochOf rho hn v i) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k = t := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  subst v
  have ht := nativeTrace_at S epochOf rho hn he hj
  refine ⟨nativeCutMap S epochOf rho hn i + j, Nat.le_add_right _ _, ?_, ?_, ?_⟩
  · rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
    have := (List.getElem?_eq_some_iff.mp hj).1
    omega
  · exact Or.inl ((projectedTrace_callAt S epochOf rho hn _ _ _).mpr
      ⟨ht.1, ht.2.2.2.2.1⟩)
  · rw [projectedTrace_time]
    exact ht.2.1

end Consensus.Goldilocks.Dynasty.Simulation
