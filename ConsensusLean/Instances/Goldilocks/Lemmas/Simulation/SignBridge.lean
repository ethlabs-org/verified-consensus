module
public import ConsensusLean.Lemmas.Model.Accepted
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Release
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.HeldRefusal

public section

/-! # Engine signings and trace signings

The two halves of the bridge between an engine signing (`EngineSignsAt`, the FG update of a
trailing poll of a public tick) and a trace signing cut of that tick:
`beforeTrailing_tick_public` identifies the engine's node state at that poll with the trace
handler's state after its AC tick and proposal steps (same key, time and signing calendar), and
`attest_mem_exec_tick` puts the attestation the FG update creates there among the tick's cuts. -/

namespace Consensus.Goldilocks.Simulation

open AsChainShape Blocks Shape Node
open Consensus.Model (pubOf)

/-- The FG update of a tick with the signing calendar on: when `ac_to_fg` reports `C` and the
attestation duty creates `a` for it, the tick's cuts contain the signing cut of `a`. -/
theorem attest_mem_exec_tick {P : Params} {A : NodeAC P} (proposer : Nat → Fin P.n)
    (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n) (st : NodeState A) (t : Time)
    (x : Nat) {C : A.Blk} {a : FG.Att P.n} {Λ' : FG.Record}
    (hC : (acToFG (tickStep proposer dg self (tickStep proposer dg self st t x .acTick).1
      t x .proposal).1 t).2.2 = some C)
    (ha : (acToFG (tickStep proposer dg self (tickStep proposer dg self st t x .acTick).1
      t x .proposal).1 t).1.fg.attest
        (acToFG (tickStep proposer dg self (tickStep proposer dg self st t x .acTick).1
          t x .proposal).1 t).1.record self C = some (a, Λ')) :
    Cut.fg (.attest C (some a)) ∈ (exec proposer dg self st t (.tick x true)).2 := by
  change _ ∈ (exec proposer dg self st t (.tick x false)).2 ++
    (tickStep proposer dg self (tickStep proposer dg self
      (tickStep proposer dg self st t x .acTick).1 t x .proposal).1 t x .fgUpdate).2
  refine List.mem_append_right _ ?_
  generalize (tickStep proposer dg self (tickStep proposer dg self st t x .acTick).1
    t x .proposal).1 = st₂ at hC ha ⊢
  exact (Compose.fgUpdate_attest_mem_iff proposer dg self st₂ t x C (some a)).mpr
    ⟨hC, by rw [ha]; rfl⟩

/-- **A signing cut of a tick is a cut of its FG update**, which the signing calendar runs. -/
theorem attest_of_mem_exec_tick {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {self : Fin P.n} {st : NodeState A} {t : Time}
    {x : Nat} {sg : Bool} {C : A.Blk} {a : FG.Att P.n}
    (h : Cut.fg (.attest C (some a)) ∈ (exec proposer dg self st t (.tick x sg)).2) :
    sg = true ∧ Cut.fg (.attest C (some a)) ∈ (tickStep proposer dg self
      (tickStep proposer dg self (tickStep proposer dg self st t x .acTick).1 t x .proposal).1 t x
        .fgUpdate).2 := by
  obtain ⟨_, hx⟩ := Compose.signed_only_in_ticks proposer dg self st t _ C a h
  cases hx
  refine ⟨rfl, (List.mem_append.mp (show _ ∈ (exec proposer dg self st t (.tick x false)).2 ++ _
    from h)).resolve_left fun h' => ?_⟩
  obtain ⟨_, hx⟩ := Compose.signed_only_in_ticks proposer dg self st t _ C a h'
  cases hx

/-- The node's tick at a public time queues the votes of its AC tick. -/
private theorem nodeTick_outbox_public {binding : VoteBinding} {sp : AC.ACParams}
    {sign : Fin sp.n → Time → Bool} (st : State sp binding) (h : sp.toParams.IsPublic st.now)
    (h0 : st.outbox = []) :
    (nodeTick st sign).outbox = emitted [(Node.acCall st.self st.node st.now .tick).2] := by
  rw [nodeTick_eq (sign := _), ite_eq_left h]
  simp [apply, h0]

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- At the proposal duty of a public tick the node state is the trace handler's after its AC tick,
whose votes are queued. -/
private theorem atProposal_tick_public (hv : rho.StructuralValid) (v : V) (i : Nat) (t : Time)
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t) :
    let st := shapeOf S hn (atProposal S rho v (rho.stateBefore i v) t)
    let a := Node.acCall (rho.ownKey v) (stateAt S rho hn v i).node t .tick
    st.node = a.1 ∧ st.outbox = emitted [a.2] := by
  have hsel := poll_selected S rho hv v
  have hf := fgDue_eq_false S rho hn v i
  have hb := ((atMostOneVote_iff _).1 (outbox_inv S rho hn hv v i).1).2
  rw [← self_eq_ownKey S rho hn v i]
  rw [stateAt_eq] at hf hb ⊢
  obtain ⟨h1, h2, h3⟩ := leading_polls_state (release := S.release (pubOf E))
    ((rho.stateBefore i v).st.1 hn) t t.toNat hf
  constructor
  · rw [atProposal_node S rho hn v _ t hf hsel]
    exact nodeTick_node_public _ hp
  · rw [atProposal_shape S rho hn v _ t hsel]
    change (nodeTick (pollBatch (pollBatch { (rho.stateBefore i v).st.1 hn with
      now := t, ticked := false } t.toNat (S.release (pubOf E))).1 t.toNat
        (S.release (pubOf E))).1 (S.sign (pubOf E))).outbox = _
    rw [nodeTick_outbox_public _ (by rw [h3]; exact hp) (poll_poll_nil
      { (rho.stateBefore i v).st.1 hn with now := t, ticked := false } _ _ hb), h1, h2, h3]

/-- **What the engine has done before the trailing polls of a public tick.** The node state is the
trace handler's after its AC tick and proposal step, the votes those steps emit are queued, the FG
update is due exactly when the signing calendar says so, and the proposal duty has released the
canonical objects of the proposal step's blocks. -/
theorem beforeTrailing_tick_public (hv : rho.StructuralValid) (v : V) (i : Nat) (t : Time)
    (he : rho.events[i]? = some (.tick v t))
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t) :
    let nd := rho.stateBefore i v
    let st := shapeOf S hn (beforeTrailing S rho v nd t)
    let x := encodeTxs (Model.mempool rho.inbox v t)
    let a := tickStep (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
      (stateAt S rho hn v i).node t x .acTick
    let c := tickStep (runProposer S rho hn) (digestOf S rho) (rho.ownKey v) a.1 t x .proposal
    st.fgDue = S.sign (pubOf E) (rho.ownKey v) t ∧ st.node = c.1 ∧
      st.outbox = emitted a.2 ++ emitted c.2 ∧
      (rho.runDuties v (atProposal S rho v nd t) ((skeleton (pubOf E) S.vote).proposeAt t)).2 =
        blockObjs c.2 := by
  intro nd st x a c
  have hsel := poll_selected S rho hv v
  have hk := self_eq_ownKey S rho hn v i
  rw [stateAt_eq] at hk
  have hPself : (shapeOf S hn (atProposal S rho v nd t)).self = rho.ownKey v :=
    (atProposal_self S rho hn v _ t hsel).trans hk
  have hPnow := atProposal_now S rho hn v nd t hsel
  obtain ⟨hPnode, hPout⟩ := atProposal_tick_public S rho hn hv v i t hp
  have hdue : st.fgDue = S.sign (pubOf E) (rho.ownKey v) t :=
    beforeTrailing_pres S rho hn (fun st => st.fgDue = S.sign (pubOf E) (rho.ownKey v) t)
      (fun st o hs h => (recordOwn_fgDue st o hs).trans h)
      (fun st s h => (propose_fgDue st s).trans h) v _ t
      ((atProposal_fgDue S rho hn v _ t hp hsel).trans (congrArg (S.sign (pubOf E) · t) hk))
  refine ⟨hdue, ?_⟩
  rcases Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with
    ⟨hnil, hno⟩ | ⟨s, hs, hone, hts⟩
  · have hc : c = (a.1, []) := Compose.tickStep_proposal_of_not_proposes _ _ _ _ t x
      (not_proposes S hn _ _ t (fun s hs h => hno s hs (h.trans (slotTime_eq S hn s))))
    have hN : rho.runDuties v (atProposal S rho v nd t) ((skeleton (pubOf E) S.vote).proposeAt t) =
        (atProposal S rho v nd t, []) := by rw [hnil]; rfl
    simp only [st, beforeTrailing, hN, hc]
    exact ⟨hPnode, hPout.trans (List.append_nil _).symm, by rw [blockObjs_nil]; rfl⟩
  · have hts' : t = (S.params (pubOf E) hn).toParams.slotTime s :=
      hts.trans (slotTime_eq S hn s).symm
    obtain ⟨hR, ho, hn'⟩ := dutyStep_propose_full S rho hn v (atProposal S rho v nd t) s hs
      (selValid_proposer S rho hn hv.selValid s) hPself
      (by rw [hPnow, hts']; exact slotOf_slotTime _ s) (hPnow.trans hts')
      (fun hselected par info cs hprop =>
        proposal_releasable S rho hn hv v i t he s par info cs hs hone hselected hprop)
    rw [hPnode, hPnow, atProposal_mempool] at hR ho hn'
    rw [hPout] at ho
    have hN : rho.runDuties v (atProposal S rho v nd t) ((skeleton (pubOf E) S.vote).proposeAt t) =
        rho.dutyStep v (atProposal S rho v nd t) (.propose s hs) := by rw [hone]; rfl
    simp only [st, beforeTrailing, hN]
    exact ⟨hn', ho, hR⟩

end Consensus.Goldilocks.Simulation

end
