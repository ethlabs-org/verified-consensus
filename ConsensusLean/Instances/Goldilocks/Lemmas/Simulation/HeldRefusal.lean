module
public import ConsensusLean.Lemmas.Model.Accepted
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Outbox

public section

/-! # Goldilocks Simulation: the held queue at every engine cut

The engine-level reading of `HeldQueue`'s laws. After the first poll that follows the tick step
(the proposal poll sets `ticked`), an honest node's held queue is non-empty only when its release
schedule refuses release at its own time: at every cut `HeldRefused` holds unless the node's
last event was a restart (`heldRefused_inv`). So the poll of a delivery, which follows a tick at
the same time, flushes nothing, and a delivery releases no attestation (`deliver_not_att`).

Every step is proved. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node
open Consensus.Model (pubOf)

section Invariant

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **After the first poll of a tick, a non-empty held queue means the release schedule refuses
release at the node's time.** At every cut an honest node satisfies `HeldRefused` unless its last
event was a restart: a tick ends with a batch poll, which establishes it, and the gossip keeps
it; a delivery keeps the key, the clock and the held queue, then polls. -/
theorem heldRefused_inv (hv : rho.StructuralValid) (v : V) :
    ∀ i, LastRestart S rho v i ∨
      HeldRefused (S.release (pubOf E)) (stateAt S rho hn v i) := by
  have hkeep : ∀ (st : State (S.params (pubOf E) hn) S.vote) o hs,
      HeldRefused (S.release (pubOf E)) st →
      HeldRefused (S.release (pubOf E)) (recordOwn st o hs) := fun st o hs h =>
    heldRefused_of_held (recordOwn_self _ _ _) (recordOwn_now _ _ _) (recordOwn_held _ _ _) h
  refine stateAt_induction S rho hn v
    (Q := fun i st => LastRestart S rho v i ∨ HeldRefused (S.release (pubOf E)) st) ?_
    (fun i st hi h => ?_) (fun i t he _ => ?_)
    (fun i o t he ih => ?_) fun i t he _ => Or.inl (lastRestart_restart S rho he)
  · rw [stateAt_zero]
    exact Or.inr ((heldRefused_iff _).2 fun h => absurd rfl h)
  · exact h.imp_left (lastRestart_idle S rho hi)
  · have hm := List.mem_of_getElem? he
    refine Or.inr ?_
    rw [tick_of_awake S rho v _ t (hv.tick_awake v t hm)]
    apply releaseAll_pres S rho hn _ hkeep
    have hsel := poll_selected S rho hv v
    rw [duties_eq S t (hv.in_horizon _ hm).1, runDuties_fst_append]
    have hpoll : ∀ N : Model.Node (Model.protoOf (compiled (goldilocks S)) E),
        shapeOf S hn (rho.runDuties v N [.poll t.toNat]).1 =
          (pollBatch (shapeOf S hn N) t.toNat (S.release (pubOf E))).1 :=
      fun N => dutyStep_poll S rho hn v N t.toNat hsel
    rw [hpoll]
    refine heldRefused_pollBatch _ _ ?_
    -- after the proposal poll the tick flag is set, and the rest of the duties keep it
    refine (congrArg (fun n => (shapeOf S hn n).ticked) (runDuties_fst_append S rho v
      ⟨(Model.protoOf (compiled (goldilocks S)) E).clock (rho.stateBefore i v).st t
        (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]
      ((skeleton (pubOf E) S.vote).proposeAt t ++ [.poll t.toNat]))).trans ?_
    rw [← atProposal_eq]
    refine runDuties_pres S rho hn (fun st => st.ticked = true)
      (fun st o hs h => (recordOwn_ticked st o hs).trans h)
      (fun st s h => (propose_ticked st s).trans h) (fun _ _ => rfl)
      (fun st τ h => (pollBatch_ticked st τ).trans h) v _ _ ?_
    rw [atProposal_shape S rho hn v _ t hsel]
  · refine Or.inr ?_
    have h0 := ih.resolve_left (not_lastRestart_deliver S rho hv he)
    refine deliver_pres S rho hn (HeldRefused (S.release (pubOf E)))
      (fun st τ h => heldRefused_pollBatch_of_refused h τ)
      (fun st _ _ hs h => hkeep st _ hs h) v (rho.stateBefore i v) o t ?_
    rw [← stateAt_eq S rho hn v i]
    exact heldRefused_of_held (process_self _ _ _) (process_now _ _ _) (process_held _ _ _)
      h0

end Invariant

section Trailing

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- Before the first trailing poll of a tick the key, the clock, the tick flag and the held queue
are those of the tick: no duty before it flushes. -/
theorem beforeTrailing_state (hv : rho.StructuralValid) (v : V) (i : Nat) (t : Time) :
    let st := shapeOf S hn (beforeTrailing S rho v (rho.stateBefore i v) t)
    st.self = rho.ownKey v ∧ st.now = t ∧ st.ticked = true ∧
      st.held = (stateAt S rho hn v i).held := by
  have hsel := poll_selected S rho hv v
  have hf := fgDue_eq_false S rho hn v i
  have hk := self_eq_ownKey S rho hn v i
  rw [stateAt_eq] at hf hk ⊢
  refine beforeTrailing_pres S rho hn (fun st => st.self = rho.ownKey v ∧ st.now = t ∧
      st.ticked = true ∧ st.held = (shapeOf S hn (rho.stateBefore i v)).held)
    (fun st o hs h => ⟨(recordOwn_self st o hs).trans h.1, (recordOwn_now st o hs).trans h.2.1,
      (recordOwn_ticked st o hs).trans h.2.2.1, (recordOwn_held st o hs).trans h.2.2.2⟩)
    (fun st s h => ⟨(propose_self st s).trans h.1, (propose_now st s).trans h.2.1,
      (propose_ticked st s).trans h.2.2.1, (propose_held st s).trans h.2.2.2⟩) v _ t
    ⟨(atProposal_self S rho hn v _ t hsel).trans hk, atProposal_now S rho hn v _ t hsel, ?_⟩
  rw [atProposal_shape S rho hn v _ t hsel]
  refine ⟨rfl, ?_⟩
  simp only [nodeTick_held, pollBatch_held]
  simp [hf, pollBatch_fgDue, pollBatch_ticked]

end Trailing

section DeliveryReleases

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

include hn in
/-- A delivery releases only a queued vote or unsigned gossip, never an attestation. -/
theorem deliver_not_att (hv : rho.StructuralValid) {i : Nat} {v : V} {t : Time}
    {o : (Model.protoOf (compiled (goldilocks S)) E).Object}
    (he : rho.events[i]? = some (.deliver v o t)) (a : FG.Att (Fintype.card V)) :
    attObj a ∉ rho.releasesAt i := by
  have hm := List.mem_of_getElem? he
  have ht := (hv.in_horizon _ hm).1
  intro h
  simp only [Model.Run.releasesAt, he] at h
  unfold Model.Run.deliver at h
  simp only at h
  rcases List.mem_append.mp h with h | h
  · rw [deliverDuties_eq S t ht] at h
    have hrd : ∀ N : Model.Node (Model.protoOf (compiled (goldilocks S)) E),
        (rho.runDuties v N [.poll t.toNat]).2 = (rho.dutyStep v N (.poll t.toNat)).2 :=
      fun _ => rfl
    rw [hrd] at h
    rcases dutyStep_poll_sub S rho hn v _ _ _ h with ⟨b, hb, heq⟩ | ⟨τ, cs, heq⟩ |
      ⟨τ, m, w, -, heq⟩ | ⟨a', ha', -⟩
    case inr.inr.inr =>
      have hr : HeldRefused (S.release (pubOf E))
          (process (stateAt S rho hn v i) o (Model.digests rho.hash o)) := by
        rcases heldRefused_inv S rho hn hv v i with h | h
        · exact absurd h (not_lastRestart_deliver S rho hv he)
        · exact heldRefused_of_held (process_self _ _ _) (process_now _ _ _)
            (process_held _ _ _) h
      change a' ∈ pollFlush (process ((rho.stateBefore i v).st.1 hn) o
        (Model.digests rho.hash o)) (S.release (pubOf E)) at ha'
      rw [← stateAt_eq S rho hn v i, pollFlush_eq_nil hr] at ha'
      cases ha'
    case inr.inl =>
      have hmsg := congrArg Model.Obj.msg heq
      change Model.Msg.data (Body.att (encodeAtt a)) = Model.Msg.data (Body.forward τ) at hmsg
      cases hmsg
    case inr.inr.inl =>
      have hmsg := congrArg Model.Obj.msg heq
      change Model.Msg.data (Body.att (encodeAtt a)) =
        Model.Msg.data (Body.voteForward τ (encodeVote m)) at hmsg
      cases hmsg
    change (pollPre (process ((rho.stateBefore i v).st.1 hn) o
      (Model.digests rho.hash o)) (S.release (pubOf E))).outbox.head? =
      some b at hb
    rw [← stateAt_eq S rho hn v i, deliver_pollPre] at hb
    obtain ⟨w, rfl⟩ := ((oneVote_iff _ _).1 (deliver_oneVote S rho hn hv he)).1 b
      (List.mem_of_mem_head? hb)
    have hmsg := congrArg Model.Obj.msg heq
    simp only [attObj, Model.Obj.msg] at hmsg
    cases hmsg
  · have := gossip_unsigned S rho _ _ _ _ h
    simp [attObj, Model.Obj.auth] at this

end DeliveryReleases

end Consensus.Goldilocks.Simulation

end
