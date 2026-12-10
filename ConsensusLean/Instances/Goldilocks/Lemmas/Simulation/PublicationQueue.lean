module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode
import ConsensusLean.Lemmas.Model.Constant
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.GoldilocksStateAgreement
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EventGroups
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups

public section

/-! # Forwarding queues, release stamps and receipt calls -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node

variable {binding : VoteBinding}

variable {sp : AC.ACParams}

/-- A canonical, nonfuture block in a recursive receipt produces an actual block-call
record even when the store refuses it. -/
private theorem deliverRecs_block_call (io : VoteAuth sp.n binding) (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (hs : List (Header Info × Nat)) (self : Fin sp.n) (t : Time) (i : Nat)
    (B : Blk sp) (hslot : B.slot ≤ sp.toParams.slotOf t) :
    ∀ (os : List (Wire sp.n binding)) (st : NodeState (goldilocksNode sp)) (sub : Nat),
    (∃ o ∈ os, canonEvent sp io hs o = some (.block B)) →
    ∃ r ∈ deliverRecs io proposer dg hs self t i os st sub,
      ∃ accepted, r.label = .fg (.block B accepted) := by
  intro os
  induction os with
  | nil => intro st sub h; simp at h
  | cons o os ih =>
    intro st sub ⟨x, hx, he⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [deliverRecs_cons_some _ _ _ _ _ _ _ _ _ _ _ _ he]
      have hcuts : ∃ accepted cs,
          (exec proposer dg self st t (.block B)).2 = .fg (.block B accepted) :: cs := by
        rcases Node.onBlock_cuts self st t B with
          ⟨hf, _⟩ | ⟨_, ⟨_, he⟩ | ⟨_, ℓ, _, _, he⟩⟩
        · exact False.elim (not_lt.mpr hslot hf)
        · exact ⟨false, [], congrArg Prod.snd he⟩
        · exact ⟨true, [.ac ℓ], he⟩
      obtain ⟨accepted, cs, hcuts⟩ := hcuts
      have hlen : 0 < (groupRecs proposer dg self st t (Nat.pair i sub) (.block B)).length := by
        rw [length_groupRecs, hcuts]
        exact Nat.zero_lt_succ _
      refine ⟨_, List.mem_append_left _ (List.getElem_mem hlen), accepted, ?_⟩
      rw [(getElem_groupRecs proposer dg self st t (Nat.pair i sub) (.block B) 0 hlen).2.2.2.2]
      simp only [List.getElem_of_eq hcuts, List.getElem_cons_zero]
    · cases ho : canonEvent sp io hs o with
      | none =>
        rw [deliverRecs_cons_none _ _ _ _ _ _ _ _ _ _ _ ho]
        exact ih st (sub + 1) ⟨x, hx, he⟩
      | some e =>
        rw [deliverRecs_cons_some _ _ _ _ _ _ _ _ _ _ _ _ ho]
        obtain ⟨r, hr, accepted, ha⟩ := ih (exec proposer dg self st t e).1
          (sub + 1) ⟨x, hx, he⟩
        exact ⟨r, List.mem_append_right _ hr, accepted, ha⟩

private def QueueStamped (t : Time) (st : State sp binding) : Prop :=
  st.now = t ∧ ∀ q ∈ st.forwards, q.1 = t

private theorem nodeTick_forwards {sign : Fin sp.n → Time → Bool} (st : State sp binding) :
    (nodeTick st sign).forwards = st.forwards := by
  rw [nodeTick_eq (sign := _)]
  split
  · simp only [witnessedApply, acCall, List.foldl_cons, List.foldl_nil, List.flatMap_cons,
  List.nil_append,
      List.flatMap_nil, List.append_nil]
  · rfl

private theorem stamped_witnessedApply (t : Time) (st : State sp binding) origin r
    (h : QueueStamped t st) : QueueStamped t (witnessedApply st origin r) := by
  refine ⟨h.1, ?_⟩
  intro q hq
  rcases witnessedApply_forward_origin st origin r q hq with hq | ⟨B, acc, p, ws, _, _, _, rfl⟩
  · exact h.2 q hq
  · exact h.1

private theorem stamped_recordOwn (t : Time) (st : State sp binding) o hs
    (h : QueueStamped t st) : QueueStamped t (recordOwn st o hs) := by
  rw [AsChainShape.recordOwn_eq]
  split
  · exact h
  · split
    · exact stamped_witnessedApply t st _ _ h
    · exact h
  · exact h

private theorem stamped_propose (t : Time) (st : State sp binding) s
    (h : QueueStamped t st) : QueueStamped t (propose st s).1 := by
  rw [propose_eq]
  dsimp only
  split <;> exact h

private theorem stamped_nodeTick (t : Time) {sign : Fin sp.n → Time → Bool}
    (st : State sp binding)
    (h : QueueStamped t st) : QueueStamped t (nodeTick st sign) := by
  rw [nodeTick_eq (sign := _)]
  split
  · exact stamped_witnessedApply t st none _ h
  · exact h

private theorem stamped_poll {release : Fin sp.n → Time → Bool} (t : Time)
    (st : State sp binding) u (h : QueueStamped t st) :
    QueueStamped t (poll st u release).1 := by
  refine ⟨(poll_now st u).trans h.1, ?_⟩
  intro q hq
  rw [poll_forwards] at hq
  exact False.elim (List.not_mem_nil hq)

private theorem stamped_pollBatch {release : Fin sp.n → Time → Bool} (t : Time)
    (st : State sp binding) u (h : QueueStamped t st) :
    QueueStamped t (pollBatch st u release).1 := by
  rw [pollBatch_fst]
  refine stamped_poll t _ u ?_
  split
  · obtain ⟨_, hd⟩ := heldDrain_eq st
    rw [hd]
    exact h
  · exact h

private theorem stamped_process (t : Time) (st : State sp binding) o hs
    (h : QueueStamped t st) : QueueStamped t (process st o hs) := by
  refine ⟨(process_now st o hs).trans h.1, ?_⟩
  intro q hq
  rcases foldl_processOne_forward_origin (fun _ => st.self)
      (fun _ _ _ _ _ => 0) st.voteIO hs 0 q _ st 0 hq with
    hq | ⟨B, acc, p, ws, r, _, _, _, _, _, _, he, _⟩
  · exact h.2 q hq
  · rw [he]
    exact h.1

section Trace

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

theorem atProposal_forwards_nil (hv : rho.ExecutionValid) (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Time) :
    (shapeOf S hn (atProposal S rho v nd t)).forwards = [] := by
  rw [atProposal_shape S rho hn v nd t (poll_selected S rho hv v), nodeTick_forwards,
    pollBatch_fst, poll_forwards]

omit [DecidableEq V] in
/-- A proposal duty creates forwarding entries only for successful cuts of the
corresponding proposal step. Rejected release guards create no new entries. -/
theorem proposal_duty_forward_origin (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (s : Slot) (hs : 0 < s)
    (hsel : rho.sel (.proposer s) = {runProposer S rho hn s})
    (hself : (shapeOf S hn nd).self = rho.ownKey v)
    (hslot : (S.params (Model.pubOf E) hn).toParams.slotOf (shapeOf S hn nd).now = s)
    (hst : (shapeOf S hn nd).now = (S.params (Model.pubOf E) hn).toParams.slotTime s)
    (q : Time × List (Wire (Fintype.card V) S.vote))
    (hq : q ∈ (shapeOf S hn (rho.dutyStep v nd (.propose s hs)).1).forwards) :
    q ∈ (shapeOf S hn nd).forwards ∨ ∃ B acc, ∃ (p : Option (Wire (Fintype.card V) S.vote))
      (ws : List _), .fg (.block B acc) ∈ (Node.tickStep (runProposer S rho hn) (digestOf S rho)
        (rho.ownKey v) (shapeOf S hn nd).node (shapeOf S hn nd).now
        (encodeTxs nd.st.2) .proposal).2 ∧
      ((shapeOf S hn nd).node.fg.kept B.root).isNone ∧
      ((Node.tickStep (runProposer S rho hn) (digestOf S rho)
        (rho.ownKey v) (shapeOf S hn nd).node (shapeOf S hn nd).now
        (encodeTxs nd.st.2) .proposal).1.fg.kept B.root).isSome ∧
      q = ((shapeOf S hn nd).now,
        p.toList ++ ws ++ [blockObj (S.params (Model.pubOf E) hn) B]) := by
  have hact2 := act_propose_snd S hn nd s hs
  have hact1 := shapeOf_act_propose S hn nd.st s hs
  unfold Model.Run.dutyStep at hq
  split at hq
  · rename_i hselected
    change rho.ownKey v ∈ rho.sel (.proposer s) at hselected
    have hp : Proposes (P := (S.params (Model.pubOf E) hn).toParams)
        (runProposer S rho hn) (rho.ownKey v) (shapeOf S hn nd).now := by
      rw [hst, proposes_iff S hn _ _ s hs]
      exact (Finset.mem_singleton.mp (hsel ▸ hselected)).symm
    generalize (Model.protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs) = a
      at hact1 hact2 hq
    dsimp only at hq
    change a.1.1 hn = (propose (shapeOf S hn nd) s).1 at hact1
    simp only [propose_eq] at hact1 hact2
    simp only [Node.tickStep, hp, ite_true]
    rcases hr : (acProposal (shapeOf S hn nd).node (shapeOf S hn nd).now).2.2 with _ | ⟨d, p⟩
    · simp only [hr] at hact1 hact2
      erw [hact2] at hq
      simp only [Option.map_none, Option.toList_none, Model.Run.signedCandidate] at hq
      split at hq
      all_goals
        change q ∈ (a.1.1 hn).forwards at hq
        rw [hact1] at hq
        exact Or.inl hq
    · simp only [hr] at hact1 hact2
      erw [hact2] at hq
      have hrole : (Model.protoOf (compiled (goldilocks S)) E).role (.propose s hs) =
          .proposer s := rfl
      simp only [Option.map, Option.toList_some] at hq
      erw [signedCandidate_of_default_mem S rho v (.propose s hs) _ (fun mc hmc => by
        rw [List.mem_singleton.mp hmc]
        exact propose_candidateRole_item S s hs _)] at hq
      simp only [hrole, hselected, ↓reduceIte] at hq
      dsimp only [List.map] at hq
      unfold Model.releaseAll at hq
      split at hq
      · change q ∈ (recordOwn (a.1.1 hn) _ _).forwards at hq
        rw [hact1] at hq
        replace hq := Eq.mp (congrArg (fun st => q ∈ st.forwards)
          (AsChainShape.recordOwn_eq (sp := S.params (Model.pubOf E) hn)
            (binding := S.vote) _ _ _)) hq
        simp only [decodeInfo_encodeInfo] at hq
        erw [rootOf_digests_item] at hq
        dsimp only at hq
        have hb := blockOf_eq_mkBlock S rho hn (rho.ownKey v)
          (acProposal (shapeOf S hn nd).node (shapeOf S hn nd).now).1.fg
          (shapeOf S hn nd).now (encodeTxs nd.st.2) d.head p s hslot
        erw [hb] at hq
        rcases witnessedApply_forward_origin (sp := S.params (Model.pubOf E) hn)
            _ _ _ q hq with hq | ⟨B, acc, parent, ws, hB, h0, h1, hq⟩
        · exact Or.inl hq
        · refine Or.inr ⟨B, acc, parent, ws, ?_, ?_, ?_, hq⟩
          · simp only [Node.proposeBlock]
            exact List.mem_cons_of_mem _ (by simpa only [hself] using hB)
          · exact h0
          · simp only [Node.proposeBlock]
            simpa only [hself] using h1
      · change q ∈ (a.1.1 hn).forwards at hq
        rw [hact1] at hq
        exact Or.inl hq
  · exact Or.inl hq

omit [DecidableEq V] in
/-- A proposal duty's new forwarding entry is the one `witnessedQueueAccepted` builds for the
proposed
block from the state after `ac_proposal`: its parent's lookup and its witness roots' stored
wrappers, read against that state's kept parent state. -/
theorem proposal_duty_forward_entry (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (s : Slot) (hs : 0 < s)
    (hslot : (S.params (Model.pubOf E) hn).toParams.slotOf (shapeOf S hn nd).now = s)
    (q : Time × List (Wire (Fintype.card V) S.vote))
    (hq : q ∈ (shapeOf S hn (rho.dutyStep v nd (.propose s hs)).1).forwards) :
    q ∈ (shapeOf S hn nd).forwards ∨ ∃ B : Blk (S.params (Model.pubOf E) hn),
      B.RootOk (digestOf S rho) ∧ B.parent ≠ none ∧
      ((acProposal (shapeOf S hn nd).node (shapeOf S hn nd).now).1.fg.kept B.root).isNone ∧
      ((Node.onBlock (shapeOf S hn nd).self (acProposal (shapeOf S hn nd).node
        (shapeOf S hn nd).now).1 (shapeOf S hn nd).now B).1.fg.kept B.root).isSome ∧
      ∃ root, ∃ p : Option (Wire (Fintype.card V) S.vote), B.parent = some root ∧
        q = ((shapeOf S hn nd).now, p.toList ++
          (witnessRoots (S.params (Model.pubOf E) hn) ((acProposal (shapeOf S hn nd).node
            (shapeOf S hn nd).now).1.fg.keptσ root) B).filterMap (shapeOf S hn nd).wrappers ++
          [blockObj (S.params (Model.pubOf E) hn) B]) := by
  have hact2 := act_propose_snd S hn nd s hs
  have hact1 := shapeOf_act_propose S hn nd.st s hs
  unfold Model.Run.dutyStep at hq
  split at hq
  · rename_i hselected
    change rho.ownKey v ∈ rho.sel (.proposer s) at hselected
    generalize (Model.protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs) = a
      at hact1 hact2 hq
    dsimp only at hq
    change a.1.1 hn = (propose (shapeOf S hn nd) s).1 at hact1
    simp only [propose_eq] at hact1 hact2
    rcases hr : (acProposal (shapeOf S hn nd).node (shapeOf S hn nd).now).2.2 with _ | ⟨d, p⟩
    · simp only [hr] at hact1 hact2
      erw [hact2] at hq
      simp only [Option.map_none, Option.toList_none, Model.Run.signedCandidate] at hq
      split at hq
      all_goals
        change q ∈ (a.1.1 hn).forwards at hq
        rw [hact1] at hq
        exact Or.inl hq
    · simp only [hr] at hact1 hact2
      erw [hact2] at hq
      have hrole : (Model.protoOf (compiled (goldilocks S)) E).role (.propose s hs) =
          .proposer s := rfl
      simp only [Option.map, Option.toList_some] at hq
      erw [signedCandidate_of_default_mem S rho v (.propose s hs) _ (fun mc hmc => by
        rw [List.mem_singleton.mp hmc]
        exact propose_candidateRole_item S s hs _)] at hq
      simp only [hrole, hselected, ↓reduceIte] at hq
      dsimp only [List.map] at hq
      unfold Model.releaseAll at hq
      split at hq
      · change q ∈ (recordOwn (a.1.1 hn) _ _).forwards at hq
        rw [hact1] at hq
        replace hq := Eq.mp (congrArg (fun st => q ∈ st.forwards)
          (AsChainShape.recordOwn_eq (sp := S.params (Model.pubOf E) hn)
            (binding := S.vote) _ _ _)) hq
        simp only [decodeInfo_encodeInfo] at hq
        erw [rootOf_digests_item] at hq
        dsimp only at hq
        have hb := blockOf_eq_mkBlock S rho hn (rho.ownKey v)
          (acProposal (shapeOf S hn nd).node (shapeOf S hn nd).now).1.fg
          (shapeOf S hn nd).now (encodeTxs nd.st.2) d.head p s hslot
        erw [hb] at hq
        rcases witnessedApply_onBlock_forward_entry (sp := S.params (Model.pubOf E) hn)
            { shapeOf S hn nd with
              node := (acProposal (shapeOf S hn nd).node (shapeOf S hn nd).now).1 } _ q hq with
          hq | ⟨hf, root, p', hr, -, hq⟩
        · exact Or.inl hq
        · refine Or.inr ⟨_, ?_, by simp [Node.witnessedMkBlock], hf.1, hf.2, root, p', hr, hq⟩
          rfl
      · change q ∈ (a.1.1 hn).forwards at hq
        rw [hact1] at hq
        exact Or.inl hq
  · exact Or.inl hq

omit [DecidableEq V] in
/-- A decoded envelope's child is decoded identically inside any enclosing receipt.
Both roots are obtained from the engine hash of the child's header. -/
private theorem decoded_forward_child_in_receipt
    {o receipt : Wire (Fintype.card V) S.vote} {x : Fin (Fintype.card V)} {t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (hc : Model.Obj.Contains receipt o)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B)) :
    blockObj (S.params (Model.pubOf E) hn) B ∈ receipt.parts ∧
      decodeBlock (S.params (Model.pubOf E) hn) (binding := S.vote) (Model.digests rho.hash receipt)
        (blockObj (S.params (Model.pubOf E) hn) B) = some B := by
  have hchild : Model.Obj.Contains o (blockObj (S.params (Model.pubOf E) hn) B) := by
    obtain ⟨ws, hws⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
    rw [hws]
    apply Model.Obj.Contains.step (c := blockObj _ B)
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact Model.Obj.Contains.refl _
  have hreceipt := hc.trans hchild
  refine ⟨hreceipt, decodeBlock_transport (witnessedDecodeForward_child hd).1 ?_⟩
  exact (rootOf_digests_of_mem S rho receipt _
    (List.mem_filterMap.mpr ⟨blockObj _ B, hreceipt, rfl⟩)).trans
    (rootOf_digests_of_mem S rho o _
      (List.mem_filterMap.mpr ⟨blockObj _ B, hchild, rfl⟩)).symm

omit [DecidableEq V] in
/-- A decodable forwarding candidate of a poll comes from its pre-duty forwarding
queue, not the ordinary outbox emission (which carries no child). -/
private theorem poll_candidate_forward_queue (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (u : Nat)
    {o : Wire (Fintype.card V) S.vote} {t : Time} {p : Option (Wire (Fintype.card V) S.vote)}
    {B : Blk (S.params (Model.pubOf E) hn)}
    (ho : o ∈ rho.signedCandidate v (.poll u)
      ((Model.protoOf (compiled (goldilocks S)) E).act nd.st (.poll u)).2)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B)) :
    (t, o.carried) ∈ (shapeOf S hn nd).forwards := by
  obtain ⟨m, cs, hm, _, _, rfl⟩ := rho.mem_signedCandidate.mp ho
  rw [act_poll_snd S hn] at hm
  rcases List.mem_append.mp hm with hm | hm
  swap
  · obtain ⟨a, _, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨_, heq⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
    have hmsg := congrArg Model.Obj.msg heq
    cases hmsg
  rcases List.mem_append.mp hm with hm | hm
  swap
  · obtain ⟨⟨stamp, vote⟩, _, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨_, heq⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
    have hmsg := congrArg Model.Obj.msg heq
    cases hmsg
  rcases List.mem_append.mp hm with hm | hm
  · cases hh : (pollPre (shapeOf S hn nd) (S.release (Model.pubOf E))).outbox.head? with
    | none =>
      simp only [hh, Option.map_none, Option.toList_none] at hm
      exact False.elim (List.not_mem_nil hm)
    | some b =>
      simp only [hh, Option.map_some, Option.toList_some] at hm
      have he := List.mem_singleton.mp hm
      cases he
      obtain ⟨ws, heq⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
      have hc := congrArg Model.Obj.carried heq
      change [] = p.toList ++ ws ++ [blockObj (S.params (Model.pubOf E) hn) B] at hc
      simp at hc
  · obtain ⟨⟨stamp, children⟩, hq, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨ws, heq⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
    injection heq with _ hmsg hcs
    injection hmsg with hb
    injection hb with ht
    subst ht
    exact hq

omit [DecidableEq V] in
/-- A released poll envelope retains its pre-duty queue witness. -/
theorem poll_release_forward_queue (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (u : Nat)
    {o : Wire (Fintype.card V) S.vote} {t : Time} {p : Option (Wire (Fintype.card V) S.vote)}
    {B : Blk (S.params (Model.pubOf E) hn)}
    (ho : o ∈ (rho.dutyStep v nd (.poll u)).2)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B)) :
    (t, o.carried) ∈ (shapeOf S hn nd).forwards := by
  unfold Model.Run.dutyStep at ho
  split at ho
  · have h := poll_candidate_forward_queue S rho hn v nd u
      (Model.releaseAll_subset _ _ _ _ o ho) hd
    exact h
  · exact False.elim (List.not_mem_nil ho)

omit [DecidableEq V] in
private theorem duty_forward_stamp (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (d : (Model.protoOf (compiled (goldilocks S)) E).Duty) (u : Time)
    (hs : QueueStamped u (shapeOf S hn nd))
    {o : Wire (Fintype.card V) S.vote} {t : Time} {p : Option (Wire (Fintype.card V) S.vote)}
    {B : Blk (S.params (Model.pubOf E) hn)}
    (ho : o ∈ rho.signedCandidate v d ((Model.protoOf (compiled
        (goldilocks S)) E).act nd.st d).2)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B)) : t = u := by
  cases d with
  | poll n => exact hs.2 _ (poll_candidate_forward_queue S rho hn v nd n ho hd)
  | act s k =>
    obtain ⟨_, _, hm, _⟩ := rho.mem_signedCandidate.mp ho
    exact absurd hm List.not_mem_nil
  | propose s hpos =>
    obtain ⟨m, cs, _, _, _, rfl⟩ := rho.mem_signedCandidate.mp ho
    obtain ⟨_, he⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
    injection he with hauth hmsg _
    subst hmsg
    have hh : (ShapeRole.proposer s : ShapeRole S.vote.Kind) = .poll := by
      injection hauth with _ h
      exact (propose_candidateRole_of_not_vote S s hpos fun _ _ h => by cases h).symm.trans h
    cases hh
  | pollPropose n =>
    have hempty : ((Model.protoOf (compiled (goldilocks S)) E).act nd.st (.pollPropose n)).2 =
        [] := by
      change (Option.map _ ((goldilocks S (Model.pubOf E)).pollPropose nd.st.1 n).2).toList = []
      rw [goldilocks_pollPropose_eq S _ nd.st.1 n, dite_eq_left hn]
      rfl
    obtain ⟨m, cs, hm, _, _⟩ := rho.mem_signedCandidate.mp ho
    rw [hempty] at hm
    exact False.elim (List.not_mem_nil hm)

omit [DecidableEq V] in
theorem gossip_not_forward
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (u : Time)
    {o : Wire (Fintype.card V) S.vote} {x : Fin (Fintype.card V)} {t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (ho : o ∈ Model.gossipCandidates (Model.protoOf (compiled (goldilocks S)) E) nd.st u)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B)) : False := by
  obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp ho
  have hsign := witnessedDecodeForward_signer hd
  change none = some x at hsign
  cases hsign

private theorem dutyBatches_forward_stamp (v : V) (u : Time) :
    ∀ (ds : List (Model.protoOf (compiled (goldilocks S)) E).Duty)
      (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)),
    QueueStamped u (shapeOf S hn nd) →
    ∀ b ∈ dutyBatches rho v nd ds, ∀ o ∈ b.candidates,
    ∀ t p B, witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B) → t = u := by
  intro ds
  induction ds with
  | nil => intro nd hs b hb; rw [dutyBatches_nil] at hb; exact False.elim (List.not_mem_nil hb)
  | cons d ds ih =>
    intro nd hs b hb o ho t p B hd
    rw [dutyBatches_cons] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · split at ho
      · exact duty_forward_stamp S rho hn v nd d u hs ho hd
      · exact False.elim (List.not_mem_nil ho)
    · exact ih _ (dutyStep_pres S rho hn (QueueStamped u)
        (stamped_recordOwn u) (stamped_propose u) (stamped_nodeTick u) (stamped_pollBatch u)
        v nd d hs) b hb o ho t p B hd

private theorem runDuties_candidate_batch (v : V) :
    ∀ ds (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) o,
    o ∈ (rho.runDuties v nd ds).2 →
    ∃ b ∈ dutyBatches rho v nd ds, o ∈ b.candidates := by
  intro ds
  induction ds with
  | nil => intro nd o ho; rw [rho.runDuties_nil] at ho; exact False.elim (List.not_mem_nil ho)
  | cons d ds ih =>
    intro nd o ho
    rw [rho.runDuties_cons] at ho
    rcases List.mem_append.mp ho with ho | ho
    · rw [dutyBatches_cons]
      unfold Model.Run.dutyStep at ho
      split at ho
      · rename_i hsel
        refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [hsel, ↓reduceIte]
        exact Model.releaseAll_subset _ _ _ _ o ho
      · exact False.elim (List.not_mem_nil ho)
    · obtain ⟨b, hb, ho⟩ := ih _ o ho
      rw [dutyBatches_cons]
      exact ⟨b, List.mem_cons_of_mem _ hb, ho⟩

/-- Every engine release belongs to a concrete event batch. This inverse needs no
acceptance or provenance premise. -/
theorem released_candidate_batch {i : Nat} {v : V} {u : Time}
    (he : rho.SendsAt v i u) {o : Wire (Fintype.card V) S.vote} (ho : o ∈ rho.releasesAt i) :
    ∃ b ∈ eventBatches rho i, o ∈ b.candidates := by
  rcases he with he | ⟨receipt, he⟩
  · rw [eventBatches_eq, he]
    simp only [Model.Run.releasesAt, he, Model.Run.tick] at ho
    split at ho
    · rename_i hw
      simp only [hw, ↓reduceIte]
      rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨b, hb, ho⟩ := runDuties_candidate_batch S rho v _ _ o ho
        exact ⟨b, List.mem_append_left _ hb, ho⟩
      · exact ⟨_, List.mem_append_right _ List.mem_cons_self,
          Model.releaseAll_subset (P := Model.protoOf (compiled (goldilocks S)) E) _ _ _ _ o ho⟩
    · exact False.elim (List.not_mem_nil ho)
  · rw [eventBatches_eq, he]
    simp only [Model.Run.releasesAt, he, Model.Run.deliver] at ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨b, hb, ho⟩ := runDuties_candidate_batch S rho v _ _ o ho
      exact ⟨b, List.mem_append_left _ hb, ho⟩
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self,
        Model.releaseAll_subset (P := Model.protoOf (compiled (goldilocks S)) E) _ _ _ _ o ho⟩

/-- A forwarding candidate in an actual event batch has that event's timestamp. -/
private theorem eventBatches_forward_stamp (hv : rho.ExecutionValid) {i : Nat} {v : V}
    {u : Time} (he : rho.SendsAt v i u)
    (b : ReleaseBatch (Model.protoOf (compiled (goldilocks S)) E))
    (hb : b ∈ eventBatches rho i) {o : Wire (Fintype.card V) S.vote} (ho : o ∈ b.candidates)
    {t : Time} {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B)) : t = u := by
  rcases he with he | ⟨receipt, he⟩
  · rw [eventBatches_eq, he] at hb
    simp only at hb
    split at hb
    · rcases List.mem_append.mp hb with hb | hb
      · apply dutyBatches_forward_stamp S rho hn v u _ _ ?_ b hb o ho t p B hd
        change QueueStamped u { (rho.stateBefore i v).st.1 hn with now := u }
        rw [← stateAt_eq S rho hn v i]
        refine ⟨rfl, ?_⟩
        intro q hq
        change q ∈ (stateAt S rho hn v i).forwards at hq
        rw [forwards_empty S rho hn hv v i] at hq
        exact False.elim (List.not_mem_nil hq)
      · have heq := List.mem_singleton.mp hb
        subst b
        exact False.elim (gossip_not_forward S rho hn _ u ho hd)
    · exact False.elim (List.not_mem_nil hb)
  · rw [eventBatches_eq, he] at hb
    rcases List.mem_append.mp hb with hb | hb
    · apply dutyBatches_forward_stamp S rho hn v u _ _ ?_ b hb o ho t p B hd
      change QueueStamped u
        (process ((rho.stateBefore i v).st.1 hn) receipt (Model.digests rho.hash receipt))
      rw [← stateAt_eq S rho hn v i]
      apply stamped_process
      refine ⟨(now_eq_lastClock S rho hn hv v i).trans (lastClock_deliver S rho hv he), ?_⟩
      intro q hq
      rw [forwards_empty S rho hn hv v i] at hq
      exact False.elim (List.not_mem_nil hq)
    · have heq := List.mem_singleton.mp hb
      subst b
      exact False.elim (gossip_not_forward S rho hn _ u ho hd)

/-- An actually released forwarding envelope has the sending event's timestamp. -/
theorem released_forward_stamp (hv : rho.ExecutionValid) {i : Nat} {v : V} {u : Time}
    (he : rho.SendsAt v i u) {o : Wire (Fintype.card V) S.vote} (ho : o ∈ rho.releasesAt i)
    {t : Time} {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B)) : t = u := by
  obtain ⟨b, hb, ho⟩ := released_candidate_batch S rho he ho
  exact eventBatches_forward_stamp S rho hn hv he b hb ho hd

/-- The canonical trace follows the cut law at every call, honest or not. -/
theorem simTrace_cutLaw (hv : rho.ExecutionValid) (y : Fin (Fintype.card V)) :
    ∀ k c, (simTrace S rho hn).CallAt y k c →
      CutStep y ((simTrace S rho hn).time k) ((simTrace S rho hn).state y k) c
        ((simTrace S rho hn).post k) := by
  rw [(simTrace_encoding S rho hn).1]
  exact NodeAsChainShape.CanonicalTrace.cutLaw _ rho (traceEncoding_lawful S hn) hv y

/-- The trace state of an event's node at the event's first cut is the engine node state
before the event. -/
theorem simTrace_state_event (hv : rho.ExecutionValid) (v : V) {i : Nat}
    (hi : i ≤ rho.events.length) :
    (simTrace S rho hn).state (rho.ownKey v) (cutMap S rho hn i) = (stateAt S rho hn v i).node :=
  (simTrace_state_of S rho hn hv (fun he hnode => hnode ▸ fun hf => hv.honest_only _
    (List.mem_of_getElem? he) (rho.faultyAt_mono (hv.in_horizon _ (List.mem_of_getElem? he)).1
      hf)) i hi).symm

/-- **A record of an event that writes its block into `K` gives a fresh admission at the event's
time.** When the event's node does not keep the block's root at the event's start, a cut of the
event freshly admits the block (`KeptAt`), at the record's time. -/
theorem keptAt_of_eventCuts (hv : rho.ExecutionValid) {i : Nat} {v : V}
    {ev : Model.Event V (Wire (Fintype.card V) S.vote)} (he : rho.events[i]? = some ev)
    {r : CutRec (S.params (Model.pubOf E) hn)}
    {B : Blk (S.params (Model.pubOf E) hn)} {acc : Bool}
    (hr : r ∈ eventCuts S rho hn i) (hn' : r.node = rho.ownKey v)
    (hb : r.label = .fg (.block B acc)) (hk : r.post.fg.kept B.root = some B)
    (h0 : (stateAt S rho hn v i).node.fg.kept B.root = none) :
    ∃ m < cutMap S rho hn (i + 1),
      (simTrace S rho hn).KeptAt (rho.ownKey v) m B ∧
      (simTrace S rho hn).time m = r.time := by
  have hi : i < rho.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hr
  have hk' : (allCuts S rho hn)[cutMap S rho hn i + j]? = some r := by
    rw [allCuts_getElem?_add S rho hn i j hi hj, List.getElem?_eq_getElem hj, hej]
  have hend : cutMap S rho hn i + j < cutMap S rho hn (i + 1) := by rw [cutMap_succ]; omega
  have hcall : (simTrace S rho hn).CallAt (rho.ownKey v) (cutMap S rho hn i + j)
      (.fg (.block B acc)) :=
    ⟨by simp [simTrace_node, hk', hn'], by simp [simTrace_label, hk', hb]⟩
  have h1 : ((simTrace S rho hn).state (rho.ownKey v) (cutMap S rho hn i + j + 1)).fg.kept
      B.root = some B := by
    rw [(simTrace S rho hn).state_succ_of_call hcall, simTrace_post, hk']; exact hk
  have h0' : ((simTrace S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.kept B.root =
      none := by rw [simTrace_state_event S rho hn hv v hi.le]; exact h0
  obtain ⟨m, him, hmk, hm⟩ := RunTrace.keptAt_first (simTrace_cutLaw S rho hn hv _)
    (Nat.le_add_right _ j) h0' h1
  refine ⟨m, by omega, hm, ?_⟩
  -- `m` and the record's cut lie in the same event, whose cuts share its time.
  have hevent (l : Nat) (hl : (simTrace S rho hn).label l ≠ none)
      (hlo : cutMap S rho hn i ≤ l) (hhi : l < cutMap S rho hn (i + 1)) :
      (simTrace S rho hn).time l = ev.time := by
    obtain ⟨_, i', ev', _, he', hlo', hhi', _, _, ht', _, _⟩ := simTrace_cut_origin S rho hn hl
    have hii : i' = i := by
      rcases lt_trichotomy i' i with h | h | h
      · have := cutMap_mono S rho hn (show i' + 1 ≤ i by omega); omega
      · exact h
      · have := cutMap_mono S rho hn (show i + 1 ≤ i' by omega); omega
    subst hii
    rw [he] at he'
    cases he'
    exact ht'
  obtain ⟨acc', hcm, -, -⟩ := (RunTrace.keptAt_iff _ _ _ _).mp hm
  have htm := hevent m (by rw [hcm.2]; simp) him (by omega)
  have htk := hevent _ (by rw [hcall.2]; simp) (Nat.le_add_right _ j) hend
  rw [htm, ← htk, simTrace_time, hk']
  rfl

/-- The processing phase of an actual delivery queues only wrappers for admissions to `K` in
that delivery, at its actual time. The event-boundary queue is empty, not a premise. -/
private theorem delivery_forward_acceptance_decoded (hv : rho.ExecutionValid) {i : Nat} {v : V}
    {o : Wire (Fintype.card V) S.vote} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t))
    (q : Time × List (Wire (Fintype.card V) S.vote))
    (hq : q ∈ (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).forwards) :
    ∃ B, ∃ (p : Option (Wire (Fintype.card V) S.vote)) (ws : List _),
      ∃ k < cutMap S rho hn (i + 1),
      (simTrace S rho hn).KeptAt (rho.ownKey v) k B ∧
      (simTrace S rho hn).time k = t ∧
      q = (t, p.toList ++ ws ++ [blockObj (S.params (Model.pubOf E) hn) B]) ∧
      decodeBlock (S.params (Model.pubOf E) hn) (binding := S.vote) (Model.digests rho.hash o)
        (blockObj (S.params (Model.pubOf E) hn) B) = some B ∧
      Model.Obj.Contains o (blockObj (S.params (Model.pubOf E) hn) B) := by
  have ht : (stateAt S rho hn v i).now = t :=
    (now_eq_lastClock S rho hn hv v i).trans (lastClock_deliver S rho hv he)
  rcases foldl_processOne_forward_origin (runProposer S rho hn) (digestOf S rho)
      (stateAt S rho hn v i).voteIO (Model.digests rho.hash o) i q _ (stateAt S rho hn v i) 0
      hq with
    h | ⟨B, acc, p, ws, r, hr, hb, hkr, hk0, hn', ht', hq, hd, ho⟩
  · rw [forwards_empty S rho hn hv v i] at h
    exact False.elim (List.not_mem_nil h)
  · simp only [self_eq_ownKey, ht] at hr ht' hq
    have hr' : r ∈ eventCuts S rho hn i := by
      rw [eventCuts_deliver S rho hn i v o t he, ← stateAt_voteIO S rho hn v i]
      exact hr
    obtain ⟨k, hk, ha, htime⟩ := keptAt_of_eventCuts S rho hn hv he hr'
      (hn'.trans (self_eq_ownKey S rho hn v i)) hb hkr hk0
    exact ⟨B, p, ws, k, hk, ha, htime.trans ht', hq, hd,
      contains_of_mem_delivered ho⟩

/-- Digest-backed decoding identifies the exact accepted block behind a delivery queue
entry. Wire equality supplies its header, not its root. -/
private theorem delivery_decoded_forward_acceptance (hv : rho.ExecutionValid)
    {i : Nat} {v : V} {receipt o : Wire (Fintype.card V) S.vote} {u t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {ws : List (Wire (Fintype.card V) S.vote)}
    {B : Blk (S.params (Model.pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v receipt u))
    (hq : (t, p.toList ++ ws ++ [blockObj (S.params (Model.pubOf E) hn) B]) ∈
      (process (stateAt S rho hn v i) receipt (Model.digests rho.hash receipt)).forwards)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B)) :
    ∃ k < cutMap S rho hn (i + 1),
      (simTrace S rho hn).KeptAt (rho.ownKey v) k B ∧
      (simTrace S rho hn).time k = t := by
  obtain ⟨C, p', ws', k, hk, ha, ht, heq, hc, hcontains⟩ :=
    delivery_forward_acceptance_decoded S rho hn hv he _ hq
  have htime : t = u := congrArg Prod.fst heq
  have hwire : blockObj (S.params (Model.pubOf E) hn) (binding := S.vote) B = blockObj _ C := by
    have hlast := congrArg List.getLast? (congrArg Prod.snd heq)
    simpa using hlast
  have hBC : B = C := by
    have hchild : Model.Obj.Contains o (blockObj (S.params (Model.pubOf E) hn) C) := by
      obtain ⟨ws₀, hws₀⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
      rw [← hwire, hws₀]
      apply Model.Obj.Contains.step
        (List.mem_append_right _ (List.mem_singleton_self _)) (Model.Obj.Contains.refl _)
    have hroot (r : Wire (Fintype.card V) S.vote)
        (h : Model.Obj.Contains r (blockObj (S.params (Model.pubOf E) hn) C)) :
        rootOf (Model.digests rho.hash r) (headerOf (S.params (Model.pubOf E) hn) C) =
          some (rho.hash (headerOf (S.params (Model.pubOf E) hn) C)) := by
      exact rootOf_digests_of_mem S rho r _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
    have hc' := decodeBlock_transport hc ((hroot o hchild).trans (hroot receipt hcontains).symm)
    rw [← hwire, (witnessedDecodeForward_child hd).1] at hc'
    exact Option.some.inj hc'
  subst C
  exact ⟨k, hk, ha, ht.trans htime.symm⟩

/-- A decoded forwarding object released by a delivery originates in an actual
admission to `K` in that delivery, with the same root and timestamp. -/
theorem delivery_released_forward_kept (hv : rho.ExecutionValid)
    {i : Nat} {v : V} {receipt o : Wire (Fintype.card V) S.vote} {u t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v receipt u))
    (ho : o ∈ rho.releasesAt i)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B)) :
    ∃ k < cutMap S rho hn (i + 1),
      (simTrace S rho hn).KeptAt (rho.ownKey v) k B ∧
      (simTrace S rho hn).time k = t := by
  obtain ⟨b, hb, ho⟩ := released_candidate_batch S rho (Or.inr ⟨receipt, he⟩) ho
  rw [eventBatches_eq, he] at hb
  rcases List.mem_append.mp hb with hb | hb
  · have hu := (hv.in_horizon _ (List.mem_of_getElem? he)).1
    rw [deliverDuties_eq S u hu] at hb
    erw [dutyBatches_cons, dutyBatches_nil] at hb
    have hb' := List.mem_singleton.mp hb
    subst b
    split at ho
    · have hq := poll_candidate_forward_queue S rho hn v _ u.toNat ho hd
      obtain ⟨ws, hws⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
      rw [hws] at hq
      apply delivery_decoded_forward_acceptance S rho hn hv he (ws := ws) _ hd
      rw [stateAt_eq]
      exact hq
    · exact False.elim (List.not_mem_nil ho)
  · have hb' := List.mem_singleton.mp hb
    subst b
    exact False.elim (gossip_not_forward S rho hn _ u ho hd)

/-- A decoded forwarding object released by a delivery is an entry of the queue of the delivery's
processing phase, with its exact carried objects and its stamp. -/
theorem delivery_released_forward_entry (hv : rho.ExecutionValid)
    {i : Nat} {v : V} {receipt o : Wire (Fintype.card V) S.vote} {u t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v receipt u))
    (ho : o ∈ rho.releasesAt i)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B)) :
    (t, o.carried) ∈
      (process (stateAt S rho hn v i) receipt (Model.digests rho.hash receipt)).forwards := by
  obtain ⟨b, hb, ho⟩ := released_candidate_batch S rho (Or.inr ⟨receipt, he⟩) ho
  rw [eventBatches_eq, he] at hb
  rcases List.mem_append.mp hb with hb | hb
  · have hu := (hv.in_horizon _ (List.mem_of_getElem? he)).1
    rw [deliverDuties_eq S u hu] at hb
    erw [dutyBatches_cons, dutyBatches_nil] at hb
    have hb' := List.mem_singleton.mp hb
    subst b
    split at ho
    · have hq := poll_candidate_forward_queue S rho hn v _ u.toNat ho hd
      rw [stateAt_eq]
      exact hq
    · exact False.elim (List.not_mem_nil ho)
  · have hb' := List.mem_singleton.mp hb
    subst b
    exact False.elim (gossip_not_forward S rho hn _ u ho hd)

/-- Receipt witnesses require only a block call, including a refused call. -/
private theorem blockCallAt_of_allCuts {k : Nat}
    {r : CutRec (S.params (Model.pubOf E) hn)}
    {B : Blk (S.params (Model.pubOf E) hn)} {accepted : Bool}
    (hr : (allCuts S rho hn)[k]? = some r)
    (hb : r.label = .fg (.block B accepted)) :
    (simTrace S rho hn).BlockCallAt r.node k B ∧
      (simTrace S rho hn).time k = r.time := by
  constructor
  · exact ⟨accepted, by simp [simTrace_node, hr], by simp [simTrace_label, hr, hb]⟩
  · simp [simTrace_time, hr]

/-- Once its authenticated stamp is no later than receipt, a received forwarding envelope's child
has a real processing call in that receipt, whether accepted or refused. -/
theorem received_forward_blockCall {i : Nat} {v : V}
    {receipt o : Wire (Fintype.card V) S.vote} {x : Fin (Fintype.card V)} {t u : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v receipt u))
    (hro : receipt = o)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B)) (htu : t ≤ u) :
    ∃ k < cutMap S rho hn (i + 1),
      (simTrace S rho hn).BlockCallAt (rho.ownKey v) k B ∧
      (simTrace S rho hn).time k = u := by
  subst hro
  obtain ⟨-, hdecode⟩ := decoded_forward_child_in_receipt S rho hn (.refl _) hd
  have hdel : blockObj _ B ∈ delivered (stateAt S rho hn v i).voteIO
      (Model.digests rho.hash receipt) (stateAt S rho hn v i) receipt := by
    obtain ⟨ws, ho⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
    apply carried_subset_delivered_self _ _ (not_refuses_of_data _ _ ho)
    rw [ho]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hs : (S.params (Model.pubOf E) hn).toParams.slotTime B.slot ≤ u :=
    (witnessedDecodeForward_child hd).2.trans htu
  have hslot : B.slot ≤ (S.params (Model.pubOf E) hn).toParams.slotOf u := by
    apply Nat.le_findGreatest _ hs
    have hcast := (le_slotTime (S.params (Model.pubOf E) hn).toParams B.slot).trans hs
    exact (Int.le_toNat (le_trans (Int.natCast_nonneg _) hcast)).2 hcast
  obtain ⟨r, hr, accepted, hb⟩ := deliverRecs_block_call (stateAt S rho hn v i).voteIO
    (runProposer S rho hn)
    (digestOf S rho) (Model.digests rho.hash receipt) (rho.ownKey v) u i B hslot
    (delivered (stateAt S rho hn v i).voteIO (Model.digests rho.hash receipt)
      (stateAt S rho hn v i) receipt)
    (stateAt S rho hn v i).node 0
    ⟨blockObj _ B, hdel, (canonEvent_eq _ _ _).trans (by rw [hdecode])⟩
  obtain ⟨hn', ht', _⟩ := mem_deliverRecs (sp := S.params (Model.pubOf E) hn)
    (runProposer S rho hn) (digestOf S rho)
    (rho.ownKey v) (stateAt S rho hn v i).voteIO (Model.digests rho.hash receipt) u i hr
  have hr' : r ∈ eventCuts S rho hn i := by
    rw [eventCuts_deliver S rho hn i v receipt u he, ← stateAt_voteIO S rho hn v i]
    exact hr
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hr'
  have hk : (allCuts S rho hn)[cutMap S rho hn i + j]? = some r := by
    rw [allCuts_getElem?_add S rho hn i j (List.getElem?_eq_some_iff.mp he).1 hj,
      List.getElem?_eq_getElem hj, heq]
  obtain ⟨hcall, htime⟩ := blockCallAt_of_allCuts S rho hn hk hb
  refine ⟨cutMap S rho hn i + j, ?_, hn' ▸ hcall, htime.trans ht'⟩
  rw [cutMap_succ]
  omega

private theorem dutyBatches_signer (v : V) :
    ∀ ds (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) b,
    b ∈ dutyBatches rho v nd ds → ∀ o ∈ b.candidates,
      o.signer? = some (rho.ownKey v) := by
  intro ds
  induction ds with
  | nil => intro nd b hb; rw [dutyBatches_nil] at hb; exact False.elim (List.not_mem_nil hb)
  | cons d ds ih =>
    intro nd b hb o ho
    rw [dutyBatches_cons] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · split at ho
      · obtain ⟨m, cs, _, _, _, rfl⟩ := rho.mem_signedCandidate.mp ho
        rfl
      · exact False.elim (List.not_mem_nil ho)
    · exact ih _ b hb o ho

/-- A signed forwarding object released locally is signed by that node. Carried
forwarding objects are deliberately not claimed to have the local signer. -/
theorem released_forward_signer {i : Nat} {v : V} {u : Time}
    (he : rho.SendsAt v i u) {o : Wire (Fintype.card V) S.vote} (ho : o ∈ rho.releasesAt i)
    {x : Fin (Fintype.card V)} {t : Time} {p : Option (Wire (Fintype.card V) S.vote)}
    {B : Blk (S.params (Model.pubOf E) hn)}
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B)) : x = rho.ownKey v := by
  obtain ⟨b, hb, ho⟩ := released_candidate_batch S rho he ho
  have hsign : o.signer? = some (rho.ownKey v) := by
    rcases he with he | ⟨receipt, he⟩
    all_goals
      rw [eventBatches_eq, he] at hb
      simp only at hb
    · split at hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact dutyBatches_signer S rho v _ _ b hb o ho
        · have heq := List.mem_singleton.mp hb
          subst b
          obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp ho
          have hsign := witnessedDecodeForward_signer hd
          change none = some x at hsign
          cases hsign
      · exact False.elim (List.not_mem_nil hb)
    · rcases List.mem_append.mp hb with hb | hb
      · exact dutyBatches_signer S rho v _ _ b hb o ho
      · have heq := List.mem_singleton.mp hb
        subst b
        obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp ho
        have hsign := witnessedDecodeForward_signer hd
        change none = some x at hsign
        cases hsign
  exact Option.some.inj ((witnessedDecodeForward_signer hd).symm.trans hsign)

end Trace

end Consensus.Goldilocks.Simulation
