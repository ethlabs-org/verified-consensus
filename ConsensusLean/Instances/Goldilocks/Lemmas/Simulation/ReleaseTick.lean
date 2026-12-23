module
public import ConsensusLean.Lemmas.Model.Accepted
public import ConsensusLean.Lemmas.Shape.Roles
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Release
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.VoteMember
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.SignBridge
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeOpLawsInstance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.HeldFlush

public section

/-! # Goldilocks Simulation: what the engine releases at a tick

The engine's tick of an honest node against the node's `on_tick`, release by release
(`tick_public_analysis`): at a public time it releases the queued body, the canonical objects of
the blocks of the tick's cuts, and the votes and the attestation the tick's cuts emit and sign
(`Q`, at most two bodies, drained by the two trailing polls), then unsigned gossip. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node
open Consensus.Model (pubOf)
open AC (ACParams Vote Payload ACState)

variable {binding : VoteBinding}

/-! ## A tick, duty by duty -/

section Unroll

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- What a poll step releases for the head `ob` of the outbox it pops from: the poll object of
the head, when its poll role selects the node. -/
noncomputable def relHead (v : V) (ob : Option Body) :
    List (Model.protoOf (compiled (goldilocks S)) E).Object :=
  ob.elim [] fun b =>
    if rho.ownKey v ∈ rho.sel (pollRole S.vote (pubOf E).n b) then
      [pollObj S rho v b] else []

omit [DecidableEq V] in
/-- `relHead` releases nothing for an empty outbox, and for a head `b` its poll object exactly
when its poll role selects the node. -/
theorem relHead_eq (v : V) (ob : Option Body) :
    relHead S rho v ob = ob.elim [] fun b =>
      if rho.ownKey v ∈ rho.sel (pollRole S.vote (pubOf E).n b) then
        [pollObj S rho v b] else [] := by
  rfl

/-- What the first trailing poll of a tick at `t` from the shape state `st` releases after its
ordinary body and forwards: every held attestation, oldest first, when the release schedule
allows release at `t`. -/
noncomputable def relFlush (v : V) (st : State (S.params (pubOf E) hn) S.vote)
    (t : Time) : List (Model.protoOf (compiled (goldilocks S)) E).Object :=
  (if S.release (pubOf E) st.self t then st.held else []).map (heldObj S rho v)

omit [DecidableEq V] in
/-- `relFlush` releases every held attestation when the schedule allows release at `t`. -/
theorem relFlush_eq (v : V) (st : State (S.params (pubOf E) hn) S.vote) (t : Time) :
    relFlush S rho hn v st t =
      (if S.release (pubOf E) st.self t then st.held else []).map (heldObj S rho v) := by
  rfl

omit [DecidableEq V] in
/-- Releasing the ordinary head alone gives `relHead`, from any runtime state. -/
private theorem release_head (v : V) (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (ob : Option Body) :
    (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) rho.hash (rho.ownKey v) nd
      (pollOrdinary S rho v (ob.map fun b => (b, [])))).2 = relHead S rho v ob := by
  cases ob with
  | none =>
    rw [pollOrdinary_eq]
    rfl
  | some b =>
    rw [Option.map_some]
    by_cases hk : rho.ownKey v ∈ rho.sel (pollRole S.vote (pubOf E).n b)
    · rw [pollOrdinary_some_pos S rho hk]
      have hr : Model.releasable nd.seen (pollObj S rho v b) = true := by
        simp [Model.releasable, Model.Obj.carried]
      simp only [Model.releaseAll, hr, relHead, Option.elim_some, hk]
      rfl
    · rw [pollOrdinary_some_neg S rho hk]
      simp [Model.releaseAll, relHead, hk]

omit [DecidableEq V] in
/-- A poll step of a node selected in the poll role releases `relHead` of the head of
`pollPre`'s outbox. -/
theorem dutyStep_poll_eq (v : V) (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (k : Nat) (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hempty : (shapeOf S hn nd).forwards = [])
    (hvote : (shapeOf S hn nd).voteForwards = [])
    (hfl : pollFlush (shapeOf S hn nd) (S.release (pubOf E)) = []) :
    (rho.dutyStep v nd (.poll k)).2 =
      relHead S rho v (pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head? := by
  erw [Model.Run.dutyStep_send]
  simp only [show (Model.protoOf (compiled (goldilocks S)) E).role (.poll k) = .poll from rfl,
      hsel, ↓reduceIte]
  rw [signedCandidate_poll S rho hn v nd k hsel, hempty, hvote, hfl]
  simp only [List.map_nil, List.append_nil]
  exact release_head S rho v _ _

omit [DecidableEq V] in
/-- A poll step with no forwards pending releases `relHead` of the head of `pollPre`'s outbox,
then every held attestation it flushes. -/
private theorem dutyStep_poll_first (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (k : Nat) (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hempty : (shapeOf S hn nd).forwards = [])
    (hvote : (shapeOf S hn nd).voteForwards = []) :
    (rho.dutyStep v nd (.poll k)).2 =
      relHead S rho v (pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head? ++
        (pollFlush (shapeOf S hn nd) (S.release (pubOf E))).map (heldObj S rho v) := by
  erw [Model.Run.dutyStep_send]
  simp only [show (Model.protoOf (compiled (goldilocks S)) E).role (.poll k) = .poll from rfl,
      hsel, ↓reduceIte]
  rw [signedCandidate_poll S rho hn v nd k hsel, hempty, hvote]
  simp only [List.map_nil, List.append_nil]
  rw [Model.releaseAll_append, release_head]
  exact congrArg (_ ++ ·) (releaseAll_heldObj S rho v _ _ _)

omit [DecidableEq V] in
/-- Exact poll release decomposition at the actual candidate prefix. The suffix is run on
the state and holdings left by the ordinary head, not the pre-poll holdings. -/
private theorem dutyStep_poll_batch (v : V) (nd : Model.Node (Model.protoOf (compiled
    (goldilocks S)) E))
    (k : Nat) (hsel : rho.ownKey v ∈ rho.sel .poll) :
    let P := (Model.protoOf (compiled (goldilocks S)) E)
    let start : Model.Node P := ⟨(P.act nd.st (.poll k)).1, nd.seen⟩
    let ordinary := pollOrdinary S rho v
      ((pollPre (shapeOf S hn nd) (S.release (pubOf E))).outbox.head?.map fun b => (b, []))
    let headRelease := Model.releaseAll P rho.hash (rho.ownKey v) start ordinary
    let forwards : List P.Object := (shapeOf S hn nd).forwards.map
      (fun p => (Model.Obj.mk (.signed (rho.ownKey v) .poll) (.data (.forward p.1)) p.2 :
        P.Object)) ++
      (shapeOf S hn nd).voteForwards.map (fun p =>
        (Model.Obj.mk (.signed (rho.ownKey v) .poll)
          (.data (.voteForward p.1 (encodeVote p.2.1))) [p.2.2] : P.Object)) ++
      (pollFlush (shapeOf S hn nd) (S.release (pubOf E))).map (heldObj S rho v)
    (rho.dutyStep v nd (.poll k)).2 = headRelease.2 ++
      (Model.releaseAll P rho.hash (rho.ownKey v) headRelease.1 forwards).2 := by
  dsimp only
  erw [Model.Run.dutyStep_send]
  simp only [show (Model.protoOf (compiled (goldilocks S)) E).role (.poll k) = .poll from rfl,
      hsel, ↓reduceIte]
  rw [signedCandidate_poll S rho hn v nd k hsel]
  simp only [List.append_assoc]
  exact congrArg Prod.snd (Model.releaseAll_append _ _ _ _ _)

end Unroll

/-! ## The releases of a public tick -/

section TickPublic

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- A tick's three leading duties release the head of the node's outbox: the clock clears the tick
flag, so the first poll releases only the queued body; the second and the node's tick nothing. -/
theorem leading_releases (hv : rho.StructuralValid) (v : V) (i : Nat) (t : Time) :
    (rho.runDuties v ⟨(Model.protoOf (compiled (goldilocks S)) E).clock (rho.stateBefore i v).st t
      (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
      ([.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] :
        List (Model.protoOf (compiled (goldilocks S)) E).Duty)).2 =
      relHead S rho v (stateAt S rho hn v i).outbox.head? := by
  have hsel := poll_selected S rho hv v
  have hf := fgDue_eq_false S rho hn v i
  have hb := ((atMostOneVote_iff _).1 (outbox_inv S rho hn hv v i).1).2
  have hw := forwards_empty S rho hn hv v i
  have hvw := voteForwards_empty S rho hn hv v i
  rw [stateAt_eq] at hf hb hw hvw ⊢
  set nd := rho.stateBefore i v
  set N0 : Model.Node (Model.protoOf (compiled (goldilocks S)) E) :=
    ⟨(Model.protoOf (compiled (goldilocks S)) E).clock nd.st t (Model.mempool rho.inbox v t),
      nd.seen⟩
  set N1 := (rho.dutyStep v N0 (.poll t.toNat)).1
  have hS0 : shapeOf S hn N0 = { shapeOf S hn nd with now := t, ticked := false } := rfl
  have hS1 : shapeOf S hn N1 = (pollBatch (shapeOf S hn N0) t.toNat (S.release (pubOf E))).1 :=
    dutyStep_poll S rho hn v N0 _ hsel
  have hR1 := dutyStep_poll_eq S rho hn v N0 t.toNat hsel hw hvw (pollFlush_of_unticked _ rfl)
  have hR2 := dutyStep_poll_eq S rho hn v N1 t.toNat hsel
    (by rw [hS1]; exact pollBatch_forwards _ _) (by rw [hS1]; exact pollBatch_voteForwards _ _)
    (pollFlush_of_unticked _ (by rw [hS1, pollBatch_ticked]; rfl))
  have hpre0 : pollPre (shapeOf S hn N0) (S.release (pubOf E)) = shapeOf S hn N0 := by
    rw [pollPre_eq, hS0]; simp [hf]
  have hpre1 : pollPre (shapeOf S hn N1) (S.release (pubOf E)) = shapeOf S hn N1 := by
    rw [pollPre_eq, hS1, pollBatch_fgDue]; rfl
  have hout1 : (shapeOf S hn N1).outbox = [] := by
    rw [hS1, pollBatch_outbox, hpre0]
    exact List.eq_nil_of_length_eq_zero (by rw [List.length_tail]; exact Nat.sub_eq_zero_of_le hb)
  rw [hpre0] at hR1
  rw [hpre1, hout1] at hR2
  change (rho.dutyStep v N0 (.poll t.toNat)).2 ++ (rho.dutyStep v N1 (.poll t.toNat)).2 ++
    (rho.dutyStep v (rho.dutyStep v N1 (.poll t.toNat)).1 (.pollPropose t.toNat)).2 = _
  rw [hR1, hR2, dutyStep_pollPropose_snd S rho hn]
  simp only [relHead, List.head?_nil, Option.elim_none, List.append_nil]
  rfl

omit [DecidableEq V] in
/-- The tick's two trailing polls, after the tick step (the tick flag set): the first releases
the head of the outbox after the FG update when it is due (`pollPre`), the pending forwards, then
every held attestation it flushes; the second releases the second body and flushes nothing. -/
private theorem trailing_polls (v : V) (N4 : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (k : Nat) (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hk4 : (shapeOf S hn N4).ticked = true) :
    let N5 := (rho.dutyStep v N4 (.poll k)).1
    ∃ F : List (Model.protoOf (compiled (goldilocks S)) E).Object,
    (rho.dutyStep v N4 (.poll k)).2 =
        relHead S rho v (pollPre (shapeOf S hn N4) (S.release (pubOf E))).outbox.head? ++ F ++
          (pollFlush (shapeOf S hn N4) (S.release (pubOf E))).map (heldObj S rho v) ∧
      N5.seen = N4.seen ++
        (relHead S rho v (pollPre (shapeOf S hn N4) (S.release (pubOf E))).outbox.head? ++ F ++
          (pollFlush (shapeOf S hn N4) (S.release (pubOf E))).map (heldObj S rho v)) ∧
      (rho.dutyStep v N5 (.poll k)).2 =
        relHead S rho v (pollPre (shapeOf S hn N4) (S.release (pubOf E))).outbox.tail.head? ∧
      (shapeOf S hn (rho.dutyStep v N5 (.poll k)).1).outbox =
        (pollPre (shapeOf S hn N4) (S.release (pubOf E))).outbox.tail.tail ∧
      (∀ o ∈ F, (∃ τ cs, o = .mk (.signed (rho.ownKey v) .poll) (.data (.forward τ)) cs) ∨
        ∃ τ, ∃ m : AC.Vote (Fintype.card V), ∃ w, o = .mk (.signed (rho.ownKey v) .poll)
          (.data (.voteForward τ (encodeVote m))) [w]) := by
  intro N5
  have hS5 : shapeOf S hn N5 = (pollBatch (shapeOf S hn N4) k (S.release (pubOf E))).1 :=
    dutyStep_poll S rho hn v N4 _ hsel
  have hpre5 : pollPre (shapeOf S hn N5) (S.release (pubOf E)) = shapeOf S hn N5 := by
    rw [pollPre_eq]; rw [hS5, pollBatch_fgDue]; rfl
  have hout5 : (shapeOf S hn N5).outbox =
      (pollPre (shapeOf S hn N4) (S.release (pubOf E))).outbox.tail := by
    rw [hS5, pollBatch_outbox]
  have hR5 := dutyStep_poll_batch S rho hn v N4 k hsel
  dsimp only at hR5
  rw [Model.releaseAll_append, releaseAll_heldObj] at hR5
  let P := Model.protoOf (compiled (goldilocks S)) E
  let start : Model.Node P := ⟨(P.act N4.st (.poll k)).1, N4.seen⟩
  let head := Model.releaseAll P rho.hash (rho.ownKey v) start
    (pollOrdinary S rho v
      ((pollPre (shapeOf S hn N4) (S.release (pubOf E))).outbox.head?.map fun b => (b, [])))
  let F := (Model.releaseAll P rho.hash (rho.ownKey v) head.1
    ((shapeOf S hn N4).forwards.map (fun p =>
      .mk (.signed (rho.ownKey v) .poll) (.data (.forward p.1)) p.2) ++
     (shapeOf S hn N4).voteForwards.map (fun p =>
      .mk (.signed (rho.ownKey v) .poll)
        (.data (.voteForward p.1 (encodeVote p.2.1))) [p.2.2]))).2
  change (rho.dutyStep v N4 (.poll k)).2 =
    (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) rho.hash (rho.ownKey v)
      ⟨(Shape.send ((goldilocks S) (Model.pubOf E)) N4.st (.poll k)).1, N4.seen⟩
      (pollOrdinary S rho v ((pollPre (shapeOf S hn N4) (S.release (pubOf E))).outbox.head?.map
        fun b => (b, [])))).2 ++ (F ++
          (pollFlush (shapeOf S hn N4) (S.release (pubOf E))).map (heldObj S rho v)) at hR5
  rw [release_head, ← List.append_assoc] at hR5
  have hR6 := dutyStep_poll_eq S rho hn v N5 k hsel
    (by rw [hS5]; exact pollBatch_forwards _ _) (by rw [hS5]; exact pollBatch_voteForwards _ _)
    (pollFlush_eq_nil (hS5 ▸ heldRefused_pollBatch _ _ hk4))
  rw [hpre5, hout5] at hR6
  have e5 := dutyStep_seen S rho v N4 (.poll k)
  rw [hR5] at e5
  refine ⟨F, hR5, e5, hR6, ?_, ?_⟩
  · have e6 := dutyStep_poll S rho hn v N5 k hsel
    rw [e6, pollBatch_outbox, hpre5, hout5]
  · intro o ho
    change o ∈ (Model.releaseAll _ _ _ _ (_ ++ _)).2 at ho
    rcases List.mem_append.mp (Model.releaseAll_subset _ _ _ _ o ho) with ho | ho
    · obtain ⟨⟨τ, cs⟩, _, rfl⟩ := List.mem_map.mp ho
      exact Or.inl ⟨τ, cs, rfl⟩
    · obtain ⟨⟨τ, m, w⟩, _, rfl⟩ := List.mem_map.mp ho
      exact Or.inr ⟨τ, m, w, rfl⟩

/-- The node of `v` after the first three duties of its tick at `t` from `nd`. -/
noncomputable def preNode (v : V) (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (t : Time) : Model.Node (Model.protoOf (compiled (goldilocks S)) E) :=
  (rho.dutyStep v (rho.dutyStep v (rho.dutyStep v
    ⟨(Model.protoOf (compiled (goldilocks S)) E).clock nd.st t (Model.mempool rho.inbox v t),
      nd.seen⟩ (.poll t.toNat)).1 (.poll t.toNat)).1 (.pollPropose t.toNat)).1

/-- **The releases of a public tick.** At an honest node's tick at a public time (when its slot
proposal carries only seen objects), the engine releases, in order: the queued body (at most one)
against the node's `seen`, the canonical objects of the blocks of the node's tick cuts, the first
and the second body of `Q` against the `seen` before each, and unsigned gossip; `Q` is the votes
the tick's cuts emit followed by the attestation they sign, at most two bodies, when the release
schedule allows release at the tick's time (otherwise the attestation is held). The held
attestations (`relFlush`) leave at the end of the first trailing poll's batch, after its body and
forwards: only `pollPropose` sets the tick flag, so the leading polls flush nothing. -/
theorem tick_public_analysis (hv : rho.StructuralValid) {i : Nat} {v : V} {t : Time}
    (_hv' : v ∉ rho.faultyAt 0) (he : rho.events[i]? = some (.tick v t))
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t)
    (_hrel : ∀ s (hs : 0 < s), (skeleton (pubOf E) S.vote).proposeAt t = [.propose s hs] →
      rho.ownKey v ∈ rho.sel (.proposer s) → ∀ par info cs,
      (propose (shapeOf S hn (preNode S rho v (rho.stateBefore i v) t)) s).2 =
        some (par, info, cs) →
      ∀ o ∈ cs, o ∈ Model.closure (preNode S rho v (rho.stateBefore i v) t).seen) :
    ∃ (N4 N5 : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (Q : List Body)
      (R4 F G : List (Model.protoOf (compiled (goldilocks S)) E).Object),
      rho.releasesAt i =
        relHead S rho v (stateAt S rho hn v i).outbox.head? ++ R4 ++
          (relHead S rho v Q.head? ++ F ++ relFlush S rho hn v (stateAt S rho hn v i) t) ++
          relHead S rho v Q.tail.head? ++ G ∧
      N4.seen = (rho.stateBefore i v).seen ++
        relHead S rho v (stateAt S rho hn v i).outbox.head? ++ R4 ∧
      N5.seen = N4.seen ++
        (relHead S rho v Q.head? ++ F ++ relFlush S rho hn v (stateAt S rho hn v i) t) ∧
      (∀ o ∈ F, (∃ τ cs, o = .mk (.signed (rho.ownKey v) .poll) (.data (.forward τ)) cs) ∨
        ∃ τ, ∃ m : AC.Vote (Fintype.card V), ∃ w, o = .mk (.signed (rho.ownKey v) .poll)
          (.data (.voteForward τ (encodeVote m))) [w]) ∧
      (∀ o ∈ G, o.auth = .none) ∧ Q.length ≤ 2 ∧
      Q = emitted
        (exec (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
          (stateAt S rho hn v i).node t
          (.tick (encodeTxs (Model.mempool rho.inbox v t)) (S.sign (pubOf E)
            (rho.ownKey v) t))).2 ++
        (if S.release (pubOf E) (rho.ownKey v) t then
          attBodies (exec (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
            (stateAt S rho hn v i).node t
            (.tick (encodeTxs (Model.mempool rho.inbox v t)) (S.sign (pubOf E) (rho.ownKey v) t))).2
          else []) ∧
      R4 = blockObjs (exec (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
          (stateAt S rho hn v i).node t
          (.tick (encodeTxs (Model.mempool rho.inbox v t)) (S.sign (pubOf E) (rho.ownKey v) t))).2 ∧
      (∀ c ∈ R4, ∀ x ∈ c.carried, x ∈ Model.closure ((rho.stateBefore i v).seen ++
        relHead S rho v (stateAt S rho hn v i).outbox.head?)) ∧
      N5 = (rho.dutyStep v N4 (.poll t.toNat)).1 := by
  have hm := List.mem_of_getElem? he
  have ht : 0 ≤ t := (hv.in_horizon _ hm).1
  have hsel := poll_selected S rho hv v
  have hb := ((atMostOneVote_iff _).1 (outbox_inv S rho hn hv v i).1).2
  rw [stateAt_eq] at hb
  have hlen := beforeTrailing_outbox S rho hn v _ t ht hb hsel
  have hlead := leading_releases S rho hn hv v i t
  have hseen : (atProposal S rho v (rho.stateBefore i v) t).seen =
      (rho.stateBefore i v).seen ++ relHead S rho v (stateAt S rho hn v i).outbox.head? := by
    rw [atProposal_eq, runDuties_seen, hlead]
  obtain ⟨hs, hw, hk, hh⟩ := beforeTrailing_state S rho hn hv v i t
  obtain ⟨hf, hn', ho, hR4⟩ := beforeTrailing_tick_public S rho hn hv v i t he hp
  have hcuts := onTick_cuts (sp := S.params (pubOf E) hn) (runProposer S rho hn) (digestOf S rho)
    (rho.ownKey v) (stateAt S rho hn v i).node t (encodeTxs (Model.mempool rho.inbox v t))
    (S.sign (pubOf E) (rho.ownKey v) t)
  obtain ⟨hQ, hem, hbl, -⟩ := fgUpdate_outbox_eq (release := S.release (pubOf E))
    (runProposer S rho hn) (digestOf S rho) (encodeTxs (Model.mempool rho.inbox v t))
    (shapeOf S hn (beforeTrailing S rho v (rho.stateBefore i v) t))
  have hpre := pollPre_eq (shapeOf S hn (beforeTrailing S rho v (rho.stateBefore i v) t))
    (S.release (pubOf E))
  have hcar : ∀ c ∈ (rho.runDuties v (atProposal S rho v (rho.stateBefore i v) t)
      ((skeleton (pubOf E) S.vote).proposeAt t)).2, ∀ x ∈ c.carried,
      x ∈ Model.closure (atProposal S rho v (rho.stateBefore i v) t).seen := by
    intro c hc
    rcases Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with ⟨h, -⟩ | ⟨s, hs, h, -⟩
    · rw [h] at hc; exact absurd hc List.not_mem_nil
    · rw [h] at hc
      exact dutyStep_carried S rho v _ (.propose s hs) (fun _ h => by cases h) c hc
  have hseen4 := runDuties_seen S rho v ((skeleton (pubOf E) S.vote).proposeAt t)
    (atProposal S rho v (rho.stateBefore i v) t)
  rw [hseen] at hcar hseen4
  obtain ⟨F, hR5, hseen5, hR6, -, hF⟩ := trailing_polls S rho hn v
    (beforeTrailing S rho v (rho.stateBefore i v) t) t.toNat hsel hk
  have hH : (pollFlush (shapeOf S hn (beforeTrailing S rho v (rho.stateBefore i v) t))
      (S.release (pubOf E))).map (heldObj S rho v) =
        relFlush S rho hn v (stateAt S rho hn v i) t := by
    rw [relFlush_eq, pollFlush_eq, hs, hw, hk, hh, self_eq_ownKey S rho hn v i, Bool.and_true]
  rw [hH] at hR5 hseen5
  refine ⟨_, _, (pollPre (shapeOf S hn (beforeTrailing S rho v (rho.stateBefore i v) t))
      (S.release (pubOf E))).outbox, _, F, _, ?_, hseen4, hseen5, hF,
    gossip_unsigned S rho (rho.ownKey v) (rho.dutyStep v (rho.dutyStep v
      (beforeTrailing S rho v (rho.stateBefore i v) t) (.poll t.toNat)).1 (.poll t.toNat)).1 t,
    ?_, ?_, ?_, hcar, rfl⟩
  · simp only [Model.Run.releasesAt, he]
    rw [tick_unroll S rho v _ t ht (hv.tick_awake v t hm), hR5, hR6]
    exact congrArg (· ++ _ ++ _ ++ _ ++ _) hlead
  · rw [hpre]
    split_ifs
    · rcases fgUpdate_outbox_cases (release := S.release (pubOf E))
        (shapeOf S hn (beforeTrailing S rho v (rho.stateBefore i v) t)) with h | ⟨a, h⟩
      · rw [h]; omega
      · rw [h, List.length_append, List.length_singleton]; omega
    · omega
  · have hpb := tickStep_proposal_attBodies (sp := S.params (pubOf E) hn) (runProposer S rho hn)
      (digestOf S rho) (rho.ownKey v) (Node.tickStep (runProposer S rho hn) (digestOf S rho)
        (rho.ownKey v) (stateAt S rho hn v i).node t (encodeTxs (Model.mempool rho.inbox v t))
          .acTick).1 t (encodeTxs (Model.mempool rho.inbox v t))
    have hab : attBodies (Node.tickStep (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
        (stateAt S rho hn v i).node t (encodeTxs (Model.mempool rho.inbox v t)) .acTick).2 = [] :=
      attBodies_ac _
    rw [hs, hn', hw] at hQ hem
    refine Eq.trans ?_ (congrArg (fun cs => emitted cs ++
      if S.release (pubOf E) (rho.ownKey v) t then attBodies cs else []) hcuts).symm
    rw [hpre, hf]
    cases S.sign (pubOf E) (rho.ownKey v) t
    · simp only [Bool.false_eq_true, ite_false, List.append_nil, emitted_append,
        attBodies_append, hpb, ho, hab, ite_self]
    · simp only [ite_true, hQ, ho, emitted_append, attBodies_append, hem, hpb, hab,
        List.append_nil, List.nil_append]
  · rw [hs, hn', hw] at hbl
    refine hR4.trans (Eq.trans ?_ (congrArg blockObjs hcuts).symm)
    cases S.sign (pubOf E) (rho.ownKey v) t
    · simp only [Bool.false_eq_true, ite_false, List.append_nil, blockObjs_append]
      exact (congrArg (· ++ _) (blockObjs_ac _)).symm
    · simp only [ite_true, blockObjs_append, hbl, List.append_nil]
      exact (congrArg (· ++ _) (blockObjs_ac _)).symm

end TickPublic

/-! ## Which attestations a tick releases -/

section Inventory

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- An attestation's canonical object is the poll object of its attestation body, signed by its
validator. -/
theorem attObj_eq_pollObj {v : V} {b : FG.Att (Fintype.card V)} {q : Body}
    (h : (attObj b : (Model.protoOf (compiled (goldilocks S)) E).Object) = pollObj S rho v q) :
    q = .att (encodeAtt b) ∧ b.val = rho.ownKey v := by
  injection h with h1 h2 h3
  injection h1 with h4 h5
  injection h2 with h6
  exact ⟨h6.symm, h4⟩

omit [DecidableEq V] in
/-- The attestation body encoding is injective. -/
theorem encodeAtt_inj {n : Nat} {a b : FG.Att n} (h : encodeAtt a = encodeAtt b) : a = b := by
  have h1 := decodeAtt_encodeAtt a
  rw [h, decodeAtt_encodeAtt] at h1
  exact (Option.some.inj h1).symm

omit [DecidableEq V] in
/-- A member of `relHead` is the poll object of the head. -/
theorem mem_relHead {v : V} {ob : Option Body} {o}
    (h : o ∈ relHead S rho v ob) : ∃ b, ob = some b ∧ o = pollObj S rho v b := by
  cases ob with
  | none => simp [relHead] at h
  | some b =>
    simp only [relHead, Option.elim_some] at h
    split at h
    · exact ⟨b, rfl, List.mem_singleton.mp h⟩
    · exact absurd h List.not_mem_nil

omit [DecidableEq V] in
/-- No attestation object among the canonical block objects. -/
theorem attObj_not_mem_blockObjs (b : FG.Att (Fintype.card V))
    (cs : List (Cut (goldilocksNode (S.params (pubOf E) hn)))) :
    (attObj b : (Model.protoOf (compiled (goldilocks S)) E).Object) ∉
      blockObjs (sp := S.params (pubOf E) hn) cs := by
  intro h
  rw [blockObjs_eq] at h
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp h
  match c with
  | .fg (.block B _) =>
    have := List.mem_singleton.mp hc
    injection this with h1 h2 h3
    cases h2
  | .fg (.attestation _) => exact absurd hc List.not_mem_nil
  | .fg (.attest _ _) => exact absurd hc List.not_mem_nil
  | .ac _ => exact absurd hc List.not_mem_nil

omit [DecidableEq V] in
/-- An attestation body among `emitted ++ attBodies` comes from a signing cut. -/
theorem att_mem_bodies
    {cs : List (Cut (goldilocksNode (S.params (pubOf E) hn)))}
    {w : WireAtt} (h : Body.att w ∈ emitted cs ++ attBodies cs) :
    ∃ C a, Cut.fg (.attest C (some a)) ∈ cs ∧ w = encodeAtt a := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp h
    match c with
    | .ac ℓ =>
      obtain ⟨e, -, he⟩ := List.mem_map.mp hc
      cases he
    | .fg _ => exact absurd hc List.not_mem_nil
  · rw [attBodies_eq] at h
    obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp h
    match c, hc, hb with
    | .fg (.attest C (some a)), hc, hb =>
      have := List.mem_singleton.mp hb
      injection this with h1
      exact ⟨C, a, hc, h1⟩
    | .fg (.attest _ none), _, hb => exact absurd hb List.not_mem_nil
    | .fg (.block _ _), _, hb => exact absurd hb List.not_mem_nil
    | .fg (.attestation _), _, hb => exact absurd hb List.not_mem_nil
    | .ac _, _, hb => exact absurd hb List.not_mem_nil

end Inventory

section Inventory2

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- `preNode` is the engine's node at the proposal duty (`atProposal`, Steps). -/
theorem preNode_eq_atProposal (v : V) (nd : Model.Node (Model.protoOf (compiled
    (goldilocks S)) E))
    (t : Time) : preNode S rho v nd t = atProposal S rho v nd t := by
  rw [atProposal_eq]; rfl

/-- The proposal of an honest node's tick carries only objects the node has seen
(`proposal_releasable`, Steps). -/
theorem preNode_releasable (_hf : rho.point.ConstantFaults) (hv : rho.StructuralValid)
    {i : Nat} {v : V} {t : Time}
    (_hv' : v ∉ rho.faultyAt 0) (he : rho.events[i]? = some (.tick v t)) :
    ∀ s (hs : 0 < s), (skeleton (pubOf E) S.vote).proposeAt t = [.propose s hs] →
      rho.ownKey v ∈ rho.sel (.proposer s) → ∀ par info cs,
      (propose (shapeOf S hn (preNode S rho v (rho.stateBefore i v) t)) s).2 =
        some (par, info, cs) →
      ∀ o ∈ cs, o ∈ Model.closure (preNode S rho v (rho.stateBefore i v) t).seen := by
  rw [preNode_eq_atProposal]
  exact fun s hs hone hsel par info cs h =>
    proposal_releasable S rho hn hv v i t he s par info cs hs hone hsel h

/-- **What a public tick queues it releases.** A body among the votes the tick's cuts emit and, at a
time the schedule allows, the attestation they sign is released at that tick when its poll role
selects the node. -/
theorem tick_body_released (hv : rho.StructuralValid) {i : Nat} {v : V} {t : Time}
    (hv' : v ∉ rho.faultyAt 0) (he : rho.events[i]? = some (.tick v t))
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t) {q : Body}
    (hq : let cs := (exec (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
        (stateAt S rho hn v i).node t
        (.tick (encodeTxs (Model.mempool rho.inbox v t)) (S.sign (pubOf E) (rho.ownKey v) t))).2
      q ∈ emitted cs ++ if S.release (pubOf E) (rho.ownKey v) t then attBodies cs else [])
    (hk : rho.ownKey v ∈ rho.sel (pollRole S.vote (pubOf E).n q)) :
    pollObj S rho v q ∈ rho.releasesAt i := by
  obtain ⟨_, _, Q, _, _, _, heq, -, -, -, -, hlen, hQ, -⟩ :=
    tick_public_analysis S rho hn hv hv' he hp (by
      rw [preNode_eq_atProposal]
      exact fun s hs hone hsel par info cs h =>
        proposal_releasable S rho hn hv v i t he s par info cs hs hone hsel h)
  dsimp only at hq
  rw [← hQ] at hq
  have h : Q.head? = some q ∨ Q.tail.head? = some q := by
    match Q, hlen, hq with
    | [_], _, hq => exact Or.inl (congrArg some (List.mem_singleton.mp hq).symm)
    | [_, _], _, hq =>
      exact (List.mem_pair.mp hq).imp (fun h => congrArg some h.symm) fun h => congrArg some h.symm
    | _ :: _ :: _ :: _, h, _ => simp at h
  rw [heq]
  rcases h with h | h <;> simp [h, relHead_eq, hk]

/-- At a tick at a non-public time an honest node releases only its queued body, the held
attestations the release schedule lets its first trailing poll flush, and unsigned gossip. -/
theorem tick_other_releases (hv : rho.StructuralValid) {i : Nat} {v : V} {t : Time}
    (_hv' : v ∉ rho.faultyAt 0) (he : rho.events[i]? = some (.tick v t))
    (hnp : ¬ (S.params (pubOf E) hn).toParams.IsPublic t) :
    ∀ o ∈ rho.releasesAt i, o ∈ relHead S rho v
      (stateAt S rho hn v i).outbox.head? ∨ o ∈ relFlush S rho hn v (stateAt S rho hn v i) t ∨
        o.auth = .none := by
  have hm := List.mem_of_getElem? he
  have hsel := poll_selected S rho hv v
  have hb := ((atMostOneVote_iff _).1 (outbox_inv S rho hn hv v i).1).2
  rw [stateAt_eq] at hb
  have hnil : (skeleton (pubOf E) S.vote).proposeAt t = [] := by
    rcases Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with ⟨h, -⟩ | ⟨s, hs, -, hts⟩
    · exact h
    · exact absurd (hts ▸ slotTime_eq S hn s ▸
        (S.params (pubOf E) hn).toParams.slotTime_public s) hnp
  obtain ⟨hs, hw, hk, hh⟩ := beforeTrailing_state S rho hn hv v i t
  -- at a non-public time the node's tick only sets the tick flag
  have hS := atProposal_shape S rho hn v (rho.stateBefore i v) t hsel
  rw [nodeTick_eq (sign := _), ite_eq_right (by rw [pollBatch_now, pollBatch_now]; exact hnp)] at hS
  have hN : beforeTrailing S rho v (rho.stateBefore i v) t =
      atProposal S rho v (rho.stateBefore i v) t := by
    rw [beforeTrailing, hnil]; rfl
  have hpre : (pollPre (shapeOf S hn (beforeTrailing S rho v (rho.stateBefore i v) t))
      (S.release (pubOf E))).outbox = [] := by
    rw [pollPre_eq, hN, hS]
    simp only [pollBatch_fgDue, Bool.false_eq_true, ite_false]
    exact poll_poll_nil _ _ _ hb
  have hR5 := dutyStep_poll_first S rho hn v (beforeTrailing S rho v (rho.stateBefore i v) t)
    t.toNat hsel (by rw [hN, hS]; exact pollBatch_forwards _ _)
    (by rw [hN, hS]; exact pollBatch_voteForwards _ _)
  obtain ⟨-, -, -, hR6, -⟩ := trailing_polls S rho hn v
    (beforeTrailing S rho v (rho.stateBefore i v) t) t.toNat hsel hk
  rw [hpre] at hR5 hR6
  rw [pollFlush_eq, hs, hw, hk, hh, Bool.and_true] at hR5
  intro o ho
  simp only [Model.Run.releasesAt, he] at ho
  rw [tick_unroll S rho v _ t (hv.in_horizon _ hm).1 (hv.tick_awake v t hm), hR5, hR6, hnil] at ho
  rw [relFlush_eq, self_eq_ownKey S rho hn v i]
  rcases List.mem_append.mp ho with ho | ho
  · rcases List.mem_append.mp ho with ho | ho
    · rcases List.mem_append.mp ho with ho | ho
      · rcases List.mem_append.mp ho with ho | ho
        · exact Or.inl (leading_releases S rho hn hv v i t ▸ ho)
        · exact absurd ho List.not_mem_nil
      · exact Or.inr (Or.inl ho)
    · exact absurd ho List.not_mem_nil
  · exact Or.inr (Or.inr (gossip_unsigned S rho _ _ _ o ho))

end Inventory2

/-! ## The releases of a tick -/

section TickReleases

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- A signing cut of a generic handler of `self` signs an attestation of `self`. -/
theorem attest_val_of_mem_node_exec {P : Params} {A : NodeAC P}
    (proposer : Nat → Fin P.n) (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)
    (st : NodeState A) (t : Time) (e : Event A)
    {C : A.Blk} {a : FG.Att P.n}
    (h : Cut.fg (.attest C (some a)) ∈ (exec proposer dg self st t e).2) : a.val = self := by
  have key : ∀ {st st' : NodeState A} {cs},
      CutChain self t st cs st' → Cut.fg (.attest C (some a)) ∈ cs → a.val = self := by
    intro st st' cs hc
    induction hc with
    | nil => simp
    | @cons st₀ st₁ _ c cs hstep _ ih =>
      intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · subst hm
        obtain ⟨he, -, -⟩ := hstep
        exact createAtt_val he
      · exact ih hm
  exact key (Compose.exec_is_cut_chain proposer dg self st t e) h

/-- A signing cut of a handler of `self` signs an attestation of `self`. -/
theorem attest_val_of_mem_exec {sp : ACParams}
    (proposer : Nat → Fin sp.n) (dg : Digest (List (FG.Att sp.n)) (Payload sp.n)) (self : Fin sp.n)
    (st : NodeState (goldilocksNode sp)) (t : Time) (e : Event (goldilocksNode sp))
    {C : (goldilocksNode sp).Blk} {a : FG.Att sp.n}
    (h : Cut.fg (.attest C (some a)) ∈ (exec proposer dg self st t e).2) : a.val = self :=
  attest_val_of_mem_node_exec (P := sp.toParams) (A := goldilocksNode sp)
    proposer dg self st t e h

/-- A signing cut of an honest node's tick at a public time is a signing of the simulating
trace among the cuts of that engine event. -/
theorem signAt_in_tick {j : Nat} {v : V} {t : Time}
    (he : rho.events[j]? = some (.tick v t))
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t) {C} {b : FG.Att (Fintype.card V)}
    (hc : Cut.fg (.attest C (some b)) ∈ (exec (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
      (stateAt S rho hn v j).node t (.tick (encodeTxs (Model.mempool rho.inbox v t)) (S.sign
        (pubOf E) (rho.ownKey v) t))).2) :
    ∃ k, cutMap S rho hn j ≤ k ∧ k < cutMap S rho hn (j + 1) ∧
      (simTrace S rho hn).SignAt (rho.ownKey v) k b := by
  have hj : j < rho.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hEC := eventCuts_tick_public S rho hn j v t he hp
  obtain ⟨m, hm, hcm⟩ := List.getElem_of_mem hc
  have hm'' : m < (groupRecs (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
      (stateAt S rho hn v j).node t
      (Nat.pair j 0) (.tick (encodeTxs (Model.mempool rho.inbox v t)) (S.sign (pubOf E)
        (rho.ownKey v) t))).length :=
    lt_of_lt_of_eq hm
      (length_groupRecs (sp := S.params (pubOf E) hn) _ _ _ _ _ _ _).symm
  have hm' : m < (eventCuts S rho hn j).length := by
    rw [hEC, List.length_append]; omega
  have hget : (eventCuts S rho hn j)[m] = (groupRecs (runProposer S rho hn)
      (digestOf S rho) (rho.ownKey v) (stateAt S rho hn v j).node t (Nat.pair j 0)
      (.tick (encodeTxs (Model.mempool rho.inbox v t)) (S.sign (pubOf E)
        (rho.ownKey v) t)))[m] := by
    simp only [hEC]
    exact List.getElem_append_left hm''
  have hk := allCuts_getElem?_add S rho hn j m hj hm'
  rw [List.getElem?_eq_getElem hm'] at hk
  obtain ⟨hnode, -, -, -, hlab⟩ := getElem_groupRecs _ _ _ _ _ _ _ m hm''
  refine ⟨cutMap S rho hn j + m, by omega, ?_, C, ?_, ?_⟩
  · rw [cutMap_succ]; omega
  · rw [simTrace_node, hk]
    simp only [Option.elim_some]
    rw [hget]
    exact hnode
  · rw [simTrace_label, hk]
    simp only [Option.map_some]
    rw [hget, hlab, hcm]

/-- A signing cut of an honest node's tick at a public time is a signing of the simulating
trace before the end of that engine event. -/
theorem signAt_before_tick_end {j : Nat} {v : V} {t : Time}
    (he : rho.events[j]? = some (.tick v t))
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t) {C} {b : FG.Att (Fintype.card V)}
    (hc : Cut.fg (.attest C (some b)) ∈ (exec (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
      (stateAt S rho hn v j).node t (.tick (encodeTxs (Model.mempool rho.inbox v t)) (S.sign
        (pubOf E) (rho.ownKey v) t))).2) :
    ∃ k < cutMap S rho hn (j + 1), (simTrace S rho hn).SignAt (rho.ownKey v) k b :=
  let ⟨k, _, hk, hs⟩ := signAt_in_tick S rho hn he hp hc
  ⟨k, hk, hs⟩

/-- A vote emitted by a cut of `v`'s handler run from its engine state is of a slot whose vote
role selects `v` (the emission gate at the state's installed permission). -/
theorem exec_emit_selected (hv : rho.StructuralValid) {v : V} {i : Nat} {t : Time}
    {e : Event (goldilocksNode (S.params (pubOf E) hn))}
    {ℓ : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hℓ : Cut.ac ℓ ∈ (exec (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
      (stateAt S rho hn v i).node t e).2) :
    ∀ m ∈ ℓ.emits, rho.ownKey v ∈ rho.sel (S.vote.voteRole m.msg.slot) := fun m hm => by
  have h := emits_mayVote_of_mem_exec _ _ _ _ _ _ hℓ m hm
  rw [stateAt_mayVote S rho hn hv v i] at h
  exact of_decide_eq_true h

end TickReleases

end Consensus.Goldilocks.Simulation

end
