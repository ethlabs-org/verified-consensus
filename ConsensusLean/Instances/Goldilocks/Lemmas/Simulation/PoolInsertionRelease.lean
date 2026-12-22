module
public import ConsensusLean.Lemmas.Model.Accepted
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.VoteForwardQueue
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.VoteQueueStamp
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Queue
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.HeldRefusal
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts

public section

/-! # Same-event forwarding of freshly pooled votes: the node-local steps

A vote that an engine event newly inserts into a node's pool is queued as a vote-forward envelope
before the event's releasing poll. The queueing reads the node's own steps only; the release of a
delivery's queue reads two facts that depend on the fault model, and they are premises:

* `tick_pool_insertion_queued`: a tick's insertion is queued before the tick's trailing polls;
* `delivery_voteForward_released_of`: when each envelope a delivery queues has its vote held or at
  the outbox head, and the delivering node is honest at `0`, the delivery releases every one;
* `delivery_pool_insertion_queued`: a delivery's insertion is queued by its processing.

Constant faults (`Simulation/Core`) and growing faults (`Growing/Simulation/VoteForwardRelease`)
supply the premises. -/

namespace Consensus.Goldilocks.Simulation

open AsChainShape Blocks Shape Node
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **A tick's pool insertion is queued before its trailing polls.** A vote `m` that the tick
event `i` of `v` at `t` newly inserts into `v`'s pool is the envelope `(t, m)` of the shape after
the tick's leading polls and proposal duties. -/
theorem tick_pool_insertion_queued (hv : rho.StructuralValid) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (m : AC.Vote (Fintype.card V))
    (hold : m ∉ (stateAt S rho hn v i).node.ac.pool m.slot)
    (hnew : m ∈ (stateAt S rho hn v (i + 1)).node.ac.pool m.slot) :
    ∃ w, (t, m, w) ∈ (shapeOf S hn (rho.runDuties v
      ⟨(Model.protoOf (compiled (goldilocks S)) E).clock (rho.stateBefore i v).st t
        (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
      ([.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        (skeleton (pubOf E) S.vote).proposeAt t)).1).voteForwards := by
  have hsel := poll_selected S rho hv v
  have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  have hw := hv.tick_awake v t (List.mem_of_getElem? he)
  let st₀ : State (S.params (pubOf E) hn) S.vote :=
    { stateAt S rho hn v i with now := t, ticked := false }
  let st := (pollBatch (pollBatch st₀ t.toNat (S.release (pubOf E))).1 t.toNat
    (S.release (pubOf E))).1
  have hn' : st.node = (stateAt S rho hn v i).node := by
    dsimp only [st]
    rw [pollBatch_node_of_fgDue _ _ (pollBatch_fgDue _ _)
      (pollFlush_of_unticked _ (by rw [pollBatch_ticked]))]
    exact pollBatch_node_of_fgDue st₀ _ (fgDue_eq_false S rho hn v i) (pollFlush_of_unticked _ rfl)
  have hshape : shapeOf S hn (atProposal S rho v (rho.stateBefore i v) t) =
      { nodeTick st (S.sign (pubOf E)) with ticked := true } := by
    rw [atProposal_shape S rho hn v _ t hsel, ← stateAt_eq S rho hn v i]
  have hbase :
      m ∈ (shapeOf S hn (atProposal S rho v (rho.stateBefore i v) t)).node.ac.pool m.slot →
      ∃ w, (t, m, w) ∈
        (shapeOf S hn (atProposal S rho v (rho.stateBefore i v) t)).voteForwards := by
    rw [hshape]
    have ht' : st.now = t := by dsimp only [st]; rw [pollBatch_now, pollBatch_now]
    intro hm
    have hq := nodeTick_pool_insertion_queued st m (hn' ▸ hold) hm
    rwa [ht'] at hq
  have hpool : m ∈ (shapeOf S hn (rho.runDuties v
      (atProposal S rho v (rho.stateBefore i v) t)
      ((skeleton (pubOf E) S.vote).proposeAt t)).1).node.ac.pool m.slot := by
    rw [stateAt_tick S rho hn v he, tick_node_eq S rho hn v _ t ht hw hsel,
      poll_pool_eq, poll_pool_eq] at hnew
    exact hnew
  have hq := proposal_pool_insertion_queued S rho hn v
    (atProposal S rho v (rho.stateBefore i v) t) t m
    (by rw [atProposal_now S rho hn v _ t hsel]; exact hbase) hpool
  rw [atProposal_now S rho hn v _ t hsel] at hq
  erw [runDuties_fst_append]
  rw [atProposal_eq] at hq
  exact hq

/-- **A delivery releases every envelope it queues.** Premises: `hheld`, each queued object is
the canonical object of its vote, held in the seen closure or the own vote at the outbox head
(`delivery_voteForward_canonical_held`); `hv'`, the delivering node is honest at `0`, so it signs
the outbox votes. -/
theorem delivery_voteForward_released_of (hv : rho.StructuralValid) {v : V}
    (hv' : v ∉ rho.faultyAt 0)
    {i : Nat} {o : (Model.protoOf (compiled (goldilocks S)) E).Object} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t))
    (hheld : ∀ tv ∈ (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).voteForwards,
      tv.2.2 = voteObj tv.2.1 ∧
        (voteObj tv.2.1 ∈ Model.closure ((rho.stateBefore i v).seen ++ [o]) ∨
          (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).outbox.head? =
            some (.vote (encodeVote tv.2.1))))
    (tv : Time × AC.Vote (Fintype.card V) × Wire (Fintype.card V) S.vote)
    (htv : tv ∈ (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).voteForwards) :
    Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward tv.1 (encodeVote tv.2.1))) [tv.2.2] ∈ rho.releasesAt i := by
  have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  let nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E) :=
    ⟨(Model.protoOf (compiled (goldilocks S)) E).process (rho.stateBefore i v).st o
      (Model.digests rho.hash o), (rho.stateBefore i v).seen ++ [o]⟩
  have hshape : shapeOf S hn nd =
      process (stateAt S rho hn v i) o (Model.digests rho.hash o) := by
    rw [stateAt_eq]; rfl
  have hself : (shapeOf S hn nd).self = rho.ownKey v := by
    rw [hshape]; exact (process_self _ _ _).trans (self_eq_ownKey S rho hn v i)
  have hfg : (shapeOf S hn nd).fgDue = false := by
    rw [hshape]; exact (process_fgDue _ _ _).trans (fgDue_eq_false S rho hn v i)
  have hpre : pollPre (shapeOf S hn nd) (S.release (pubOf E)) = shapeOf S hn nd := by
    rw [pollPre_eq, hfg]; rfl
  have hav : ∀ q ∈ (shapeOf S hn nd).voteForwards, q.2.2 = voteObj q.2.1 ∧
      (voteObj q.2.1 ∈ Model.closure nd.seen ∨
        (shapeOf S hn nd).outbox.head? = some (.vote (encodeVote q.2.1))) := by
    intro q hq
    rw [hshape]
    exact hheld q (hshape ▸ hq)
  have hrel : ∀ q ∈ (shapeOf S hn nd).voteForwards,
      Model.Obj.mk (.signed (rho.ownKey v) .poll)
        (.data (.voteForward q.1 (encodeVote q.2.1))) [q.2.2] ∈
          (rho.dutyStep v nd (.poll t.toNat)).2 := by
    by_cases hh : ∀ q ∈ (shapeOf S hn nd).voteForwards, q.2.2 = voteObj q.2.1 ∧
        voteObj q.2.1 ∈ Model.closure nd.seen
    · exact dutyStep_poll_voteForward S rho hn v nd t.toNat (poll_selected S rho hv v) hself hh
    · push Not at hh
      obtain ⟨q, hq, hnot⟩ := hh
      obtain ⟨hz, hq'⟩ := hav q hq
      have hhead := hq'.resolve_left (hnot hz)
      obtain ⟨hsign, hk⟩ := delivery_outbox_vote_member S rho hn hv hv' i o q.2.1
        (List.mem_of_mem_head? (Option.mem_def.mpr (hshape ▸ hhead)))
      apply dutyStep_poll_voteForward_of_own_vote S rho hn v nd t.toNat
        (poll_selected S rho hv v) hself q.2.1 hsign hk (by rw [hpre]; exact hhead)
      intro r hr
      obtain ⟨hz', h | h⟩ := hav r hr
      · exact ⟨hz', Or.inr h⟩
      · have hw := Body.vote.inj (Option.some.inj (h.symm.trans hhead))
        have hd := congrArg (decodeVote (Fintype.card V)) hw
        simp only [decodeVote_encodeVote, Option.some.injEq] at hd
        exact ⟨hz', Or.inl hd⟩
  have hout := hrel tv (hshape ▸ htv)
  simp only [Model.Run.releasesAt, he]
  unfold Model.Run.deliver
  rw [deliverDuties_eq S t ht]
  apply List.mem_append_left
  erw [Model.Run.runDuties_cons]
  exact List.mem_append_left _ hout

/-- **A delivery's pool insertion is queued by its processing.** A vote `m` that the delivery
event `i` of `v` at `t` newly inserts into `v`'s pool, `v` honest at `0`, is the envelope `(t, m)`
of the processed shape. -/
theorem delivery_pool_insertion_queued (hv : rho.StructuralValid) {v : V}
    (hv' : v ∉ rho.faultyAt 0)
    {i : Nat} {o : (Model.protoOf (compiled (goldilocks S)) E).Object} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t)) (m : AC.Vote (Fintype.card V))
    (hold : m ∉ (stateAt S rho hn v i).node.ac.pool m.slot)
    (hnew : m ∈ (stateAt S rho hn v (i + 1)).node.ac.pool m.slot) :
    ∃ w, (t, m, w) ∈
      (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).voteForwards := by
  have hnow : (stateAt S rho hn v i).now = t :=
    (now_eq_lastClock S rho hn hv v i).trans (lastClock_of_deliver S rho hv v he)
  have hnode : (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).node =
      (stateAt S rho hn v (i + 1)).node := by
    rw [node_of_deliver S rho hn hv v hv' i o t he
      ((heldRefused_inv S rho hn hv v i).resolve_left (not_lastRestart_deliver S rho hv he))]
    rw [process_eq (stateAt S rho hn v i) o (Model.digests rho.hash o)]
    erw [foldl_processOne_node (sp := S.params (pubOf E) hn)
      (runProposer S rho hn) (digestOf S rho)]
    rw [self_eq_ownKey, hnow]
  rw [← hnow]
  rw [process_eq (stateAt S rho hn v i) o (Model.digests rho.hash o)]
  exact foldl_processOne_pool_insertion_queued (sp := S.params (pubOf E) hn)
    (Model.digests rho.hash o) _
    (stateAt S rho hn v i) m hold
    (show m ∈ (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).node.ac.pool m.slot
      from hnode.symm ▸ hnew)

section QueuedObjects

variable {sp : AC.ACParams}

/-- A fresh envelope's object is the own object, whose body the same handler
queues and whose vote a cut of the handler emits, or the received object of a message call
admitting that vote. -/
theorem apply_voteForward_obj (st : State sp S.vote) origin r (t : Time)
    (v : AC.Vote sp.n) (w : Wire sp.n S.vote) (h : (t, v, w) ∈ (apply st origin r).voteForwards) :
    (t, v, w) ∈ st.voteForwards ∨
      (w = voteObj v ∧ Body.vote (encodeVote v) ∈ (apply st origin r).outbox ∧
        ∃ ℓ, Cut.ac ℓ ∈ r.2 ∧ ∃ em ∈ ℓ.emits, em.msg = v) ∨
      (origin = some w ∧ ∃ ℓ, Cut.ac ℓ ∈ r.2 ∧ ℓ.call = .message v) := by
  classical
  simp only [apply, List.mem_append] at h
  obtain h | h := h
  · exact Or.inl h
  obtain ⟨u, hu, he⟩ := List.mem_filterMap.mp h
  obtain ⟨w', hw', heq⟩ := Option.map_eq_some_iff.mp he
  cases heq
  right
  have hcand := (List.mem_dedup.mp (List.mem_filter.mp hu).1)
  split_ifs at hw' with hown
  · cases hw'
    obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hown
    cases c with
    | fg _ => cases hvc
    | ac ℓ =>
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hvc
      exact Or.inl ⟨rfl, List.mem_append_right _ (mem_emitted.mpr ⟨ℓ, hc, e, he', rfl⟩),
        ℓ, hc, e, he', rfl⟩
  · refine Or.inr ⟨hw', ?_⟩
    obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hcand
    cases c with
    | fg _ => cases hvc
    | ac ℓ =>
      rcases List.mem_append.mp hvc with hm | hm
      · refine ⟨ℓ, hc, ?_⟩
        revert hm
        cases hcall : ℓ.call <;> simp
        intro h; exact h ▸ rfl
      · exact absurd (List.mem_flatMap.mpr ⟨.ac ℓ, hc, hm⟩) hown

/-- Each envelope a processed object queues carries the canonical object of its vote: the own
object of a queued own body, or the processed object itself. -/
private theorem processOne_voteForward_obj
    (hs : List (Header Info × Nat)) (st : State sp S.vote) (o : Wire sp.n S.vote)
    (t : Time) (v : AC.Vote sp.n) (w : Wire sp.n S.vote)
    (h : (t, v, w) ∈ (processOne hs st o).voteForwards) :
    (t, v, w) ∈ st.voteForwards ∨ w = voteObj v ∧
      (Body.vote (encodeVote v) ∈ (processOne hs st o).outbox ∨ w = o) := by
  have hrelay : ∀ (s : State sp S.vote) (c : Prop) (_ : Decidable c),
      (relayIf s c o).voteForwards = s.voteForwards ∧ (relayIf s c o).outbox = s.outbox := by
    intro s c _
    unfold relayIf
    split <;> exact ⟨rfl, rfl⟩
  rcases canonEvent_cases hs o with he | ⟨B, he⟩ | ⟨m, he⟩ | ⟨a, he⟩
  · simp only [AsChainShape.processOne_eq, he] at h
    exact Or.inl h
  · simp only [AsChainShape.processOne_eq, he] at h ⊢
    rw [(hrelay _ _ _).1] at h
    rw [(hrelay _ _ _).2]
    rcases apply_voteForward_obj S st none _ t v w h with h | ⟨hz, hb, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨hz, Or.inl hb⟩
    · cases h
  · simp only [AsChainShape.processOne_eq, he] at h ⊢
    rcases apply_voteForward_obj S st (some o) _ t v w h with h | ⟨hz, hb, -⟩ | ⟨h, ℓ, hℓ, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨hz, Or.inl hb⟩
    · cases Option.some.inj h
      simp only [Node.onMessage, Node.acCall, List.mem_singleton] at hℓ
      cases Cut.ac.inj hℓ
      cases hc
      rcases canonEvent_eq_some he with ⟨B, hB, -⟩ | ⟨v', hv, ho⟩ | ⟨a, ha, -⟩
      · cases hB
      · cases hv
        exact Or.inr ⟨ho, Or.inr rfl⟩
      · cases ha
  · simp only [AsChainShape.processOne_eq, he] at h ⊢
    rw [(hrelay _ _ _).1] at h
    rw [(hrelay _ _ _).2]
    rcases apply_voteForward_obj S st none _ t v w h with h | ⟨hz, hb, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨hz, Or.inl hb⟩
    · cases h

/-- Over a delivery traversal of objects from `L`, every queued object is the canonical object
of its vote: an object of `L`, or the own object whose body is queued. -/
private theorem foldl_voteForward_obj
    (hs : List (Header Info × Nat)) (L : List (Wire sp.n S.vote)) :
    ∀ (os : List (Wire sp.n S.vote)) (st : State sp S.vote), (∀ x ∈ os, x ∈ L) →
    (∀ q ∈ st.voteForwards, q.2.2 = voteObj q.2.1 ∧
      (Body.vote (encodeVote q.2.1) ∈ st.outbox ∨ q.2.2 ∈ L)) →
    ∀ q ∈ (os.foldl (processOne hs) st).voteForwards, q.2.2 = voteObj q.2.1 ∧
      (Body.vote (encodeVote q.2.1) ∈ (os.foldl (processOne hs) st).outbox ∨ q.2.2 ∈ L) := by
  intro os
  induction os with
  | nil => exact fun _ _ h0 => h0
  | cons o os ih =>
    intro st hos h0
    have hsub : st.outbox ⊆ (processOne hs st o).outbox := by
      intro x hx
      rw [processOne_outbox_eq (fun _ => st.self) (fun _ _ _ _ _ => 0)]
      exact List.mem_append_left _ hx
    refine ih (processOne hs st o) (fun x hx => hos x (List.mem_cons_of_mem _ hx)) ?_
    rintro ⟨t, v, w⟩ hq
    rcases processOne_voteForward_obj S hs st o t v w hq with hq | ⟨hz, hb | rfl⟩
    · obtain ⟨hz, hb | hb⟩ := h0 _ hq
      · exact ⟨hz, Or.inl (hsub hb)⟩
      · exact ⟨hz, Or.inr hb⟩
    · exact ⟨hz, Or.inl hb⟩
    · exact ⟨hz, Or.inr (hos _ List.mem_cons_self)⟩

end QueuedObjects

/-- **Every envelope a delivery queues carries the canonical object of its vote, held or
pending.** Each queued object is `voteObj m` for its vote `m`: the received object, a part of
the delivered receipt and so in the seen closure, or the own object, whose body is
the head of the ordinary outbox. The queue is empty at every event boundary, so the
delivery's processing is the whole history. Discharges `hheld` of
`delivery_voteForward_released_of`. -/
theorem delivery_voteForward_canonical_held (hv : rho.StructuralValid) {v : V}
    {i : Nat} {o : (Model.protoOf (compiled (goldilocks S)) E).Object} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t)) :
    ∀ tv ∈ (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).voteForwards,
      tv.2.2 = voteObj tv.2.1 ∧
        (voteObj tv.2.1 ∈ Model.closure ((rho.stateBefore i v).seen ++ [o]) ∨
          (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).outbox.head? =
            some (.vote (encodeVote tv.2.1))) := by
  intro tv htv
  have hnow : (stateAt S rho hn v i).now = t :=
    (now_eq_lastClock S rho hn hv v i).trans (lastClock_of_deliver S rho hv v he)
  have hpre : OneVote t (stateAt S rho hn v i) := by
    rcases (outbox_inv S rho hn hv v i).2 with h | h
    · exact absurd h (not_lastRestart_deliver S rho hv he)
    · rwa [hnow] at h
  have hproc := process_oneVote (digestOf S rho) (Model.digests rho.hash o)
    (hv.in_horizon _ (List.mem_of_getElem? he)).1
    (delivered (Model.digests rho.hash o) (stateAt S rho hn v i) o)
    (stateAt S rho hn v i) hnow hpre
  have hlen := ((atMostOneVote_iff _).mp hproc.atMost).2
  change (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).outbox.length ≤ 1 at hlen
  change tv ∈ ((delivered (Model.digests rho.hash o)
    (stateAt S rho hn v i) o).foldl (processOne
      (Model.digests rho.hash o)) (stateAt S rho hn v i)).voteForwards at htv
  obtain ⟨hz, hb | hL⟩ := foldl_voteForward_obj S
    (Model.digests rho.hash o) _ _ (stateAt S rho hn v i) (fun x hx => hx)
    (fun q hq => by rw [voteForwards_empty S rho hn hv v i] at hq; cases hq) tv htv
  · refine ⟨hz, Or.inr ?_⟩
    change _ ∈ (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).outbox at hb
    generalize (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).outbox = q at hb hlen ⊢
    cases q with
    | nil => cases hb
    | cons b bs =>
      cases bs with
      | nil => exact congrArg some (List.mem_singleton.mp hb).symm
      | cons c cs => simp at hlen
  · refine ⟨hz, Or.inl ?_⟩
    rw [← hz]
    exact List.mem_flatMap.mpr ⟨o, List.mem_append_right _ (List.mem_singleton_self _),
      mem_delivered _ hL⟩

end Consensus.Goldilocks.Simulation

end
