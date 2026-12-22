module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnCarriedRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnBlock
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.AttsSeen
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Coherent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Engine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Carried
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net

public section

/-! # An honest proposer holds its own block after the proposal tick

The slot-start read has not seen an item of the new slot. Its held envelopes exclude
genesis, so a FULL proposal carries a binding envelope for a non-genesis parent. The
parent is ready (`own_item_ready`) and pooled attestations are well formed (`AttsSeen`).
The ingest therefore either finds the proposed root already stored or makes a
block call on it (`ingestLog_own_proposal`). A stored root is impossible: the proposal read holds
only blocks of earlier slots (`lockSlot_proposalRead`), and roots determine wire proposals
without an observed hash collision. The block call is the own call, never refused
(`own_call_not_refused`), so the block is in the proposer's tree after the proposal tick
(`proposal_held_after`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

namespace CallLog

variable {ep : EpbsParams} {p : Model.Public}

private theorem nodeOnBlock_logs' {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B : Beacon sp.n)
    (hs : ¬ sp.toParams.slotOf t < B.slot) :
    ∃ acc, Goldilocks.Cut.fg (.block B acc) ∈ (Goldilocks.Node.onBlock k st t B).2 := by
  unfold Goldilocks.Node.onBlock
  simp only [hs, ↓reduceIte]
  split
  · exact ⟨false, List.mem_singleton_self _⟩
  · exact ⟨true, List.mem_cons_self⟩

open Classical in
/-- **The own ingest of a proposal makes a block call**, unless the block's root is already
stored. `L` is the state the propose duty of slot `s` reads, at a time of slot `s`, with its
finalized block held and its pooled attestations well formed. The proposal is fresh and
no held envelope names genesis, as proved by `proposal_read_guards`. -/
theorem ingestLog_own_proposal (L : Local ep p) (s : Nat) (hs : (params L).slot L.time = s)
    (hF : L.node.fg.F ∈ L.node.fg.tree) (hatt : AttsSeen L)
    {it : Item p.n} {args : List (Object p.n)}
    (hmem : (Model.Msg.item it, args) ∈ (act L (.propose s)).2)
    (hguards : Model.Obj.mk (.signed L.key (.proposer s)) (.item it) args ∉ L.seen ∧
      ∀ e, L.node.ac.holds e → e.root ≠ ep.genesisRoot)
    (ds : List (Item p.n × Nat)) {dg : Nat} (hds : ds.lookup it = some dg) (origin : Origin p.n) :
    (L.node.fg.blocks (it.beacon ep.genesisRoot dg L.key).root).isSome ∨
      ∃ e ∈ (ingestLog (noteProposals (act L (.propose s)).1
        [.mk (.signed L.key (.proposer s)) (.item it) args] ds)
        (.mk (.signed L.key (.proposer s)) (.item it) args) ds origin).2, ∃ acc,
        e.cut = .fg (.block (it.beacon ep.genesisRoot dg L.key) acc) := by
  have hready := FGProjection.Calls.own_item_ready L hF s _ hmem it rfl
    (.mk (.signed L.key (.proposer s)) (.item it) args) rfl ds
  generalize hX : act L (.propose s) = X at hmem hready ⊢
  unfold act at hX
  dsimp only at hX
  split at hX
  · subst hX; cases hmem
  rename_i d h hr
  subst hX
  simp only [List.mem_singleton, Prod.mk.injEq, Model.Msg.item.injEq] at hmem
  obtain ⟨hit, hargs⟩ := hmem
  dsimp only at hready ⊢
  have hpar : it.parent = parentRef ep.genesisRoot d.head.root := by rw [hit]
  have hsl : it.slot = s := by rw [hit]
  have hatts : it.atts = L.node.fg.proposalAttestations d.head := by rw [hit]
  have hpp : it.header.parentPayload = h.parentPayload := by rw [hit]
  have hbid : it.header.bid = h.bid := by rw [hit]
  set o : Object p.n := .mk (.signed L.key (.proposer s)) (.item it) args with ho
  -- the AC proposal on the erased frame
  let sp := params L
  have hp : AC.proposal sp (eraseState L.node.ac) (eraseFrame L.node.fg.toFrame) L.time =
      ((AC.proposal sp (eraseState L.node.ac) (eraseFrame L.node.fg.toFrame) L.time).1,
        some (d, h)) := Prod.ext rfl hr
  have hinj : ∀ B ∈ (eraseFrame L.node.fg.toFrame).tree,
      ∀ C ∈ (eraseFrame L.node.fg.toFrame).tree, B.root = C.root → B = C := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    have hB' : L.node.fg.blocks B.root = some B := hB.1
    have hC' : L.node.fg.blocks C.root = some C := hC.1
    change B.root = C.root at he
    rw [he, hC'] at hB'
    rw [Option.some.inj hB']
  obtain ⟨-, -, hmemh, hreadyh⟩ := AC.proposal_parent_ready sp _ _ L.time hinj hp
  obtain ⟨hbs, -⟩ := AC.proposal_bid sp _ _ L.time hp
  obtain ⟨P, hP, hdP⟩ : ∃ P, L.node.fg.blocks P.root = some P ∧ d.head = eraseBlock P := by
    rcases hmemh with ⟨P, hP, he⟩ | he
    · exact ⟨P, hP.1, he.symm⟩
    · exact ⟨L.node.fg.F, hF, he⟩
  let env := if h.parentPayload.isSome then
    (L.node.ac.envelopes.find? fun e => decide (e.1.Binds d.head id)).map Prod.fst else none
  have henv : args = Wire.carried L.key it env := by rw [hit]; exact hargs
  have hcheck : EnvelopeFor ep.genesisRoot it env ∧ ∀ e ∈ env, e.Binds P id := by
    unfold env
    cases hpp' : h.parentPayload with
    | none => exact ⟨hpp.trans hpp', by simp⟩
    | some q =>
      obtain ⟨-, ⟨w, ⟨u, hu⟩, hw, -⟩, hq⟩ := hreadyh q hpp'
      simp only [Option.isSome_some, ↓reduceIte]
      cases hf : L.node.ac.envelopes.find? (fun e => decide (e.1.Binds d.head id)) with
      | none =>
        have hn := List.find?_eq_none.mp hf (w, u) hu
        simp [hw] at hn
      | some z =>
        have hz := List.find?_some hf
        change decide (z.1.Binds d.head id) = true at hz
        replace hz := of_decide_eq_true hz
        have hne : d.head.root ≠ ep.genesisRoot := hz.2.2.1 ▸
          hguards.2 z.1 ⟨z.2, List.mem_of_find?_eq_some hf⟩
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · simp [hpar, parentRef, hne]
        · rw [hpp, hpp', hq, ← hz.2.2.2]; rfl
        · rw [hpar, FGProjection.Calls.parentRoot_parentRef]; exact hz.2.2.1
        · intro e he
          have he' : z.1 = e := Option.some.inj he
          subst e
          rw [hdP] at hz
          exact hz
  -- the ingest's guards pass
  have hfwd : ¬ Forwarding o := by rintro ⟨_, h | ⟨_, h⟩⟩ <;> cases h
  have hseen : o ∉ L.seen := hguards.1
  have hfut : ¬ futureSlot (noteProposals {L with node := (Goldilocks.Node.acProposal L.node
      L.time).1} [o] ds) o := by
    rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨i', h, hlt⟩)
    · cases h
    · cases h
    · cases h
      change (params L).slot L.time < it.slot at hlt
      omega
  unfold ingestLog
  simp only [hfwd, hfut, hready, ite_false]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (show o ∉ (noteProposals {L with node :=
      (Goldilocks.Node.acProposal L.node L.time).1} [o] ds).seen from hseen))]
  simp only [o, Model.Obj.msg, Model.Obj.auth, hds]
  by_cases hnone : (L.node.fg.blocks (it.beacon ep.genesisRoot dg L.key).root).isNone
  swap
  · left
    simpa [Option.isSome_iff_ne_none] using hnone
  right
  split
  · have hslot : ¬ (params L).toParams.slotOf L.time < it.slot := by
      change ¬ (params L).slot L.time < it.slot; omega
    obtain ⟨acc, hacc⟩ := nodeOnBlock_logs' (sp := params L) L.key _ L.time
      (it.beacon ep.genesisRoot dg L.key) hslot
    split
    · exact ⟨_, List.mem_map_of_mem hacc, acc, rfl⟩
    · exact ⟨_, List.mem_map_of_mem hacc, acc, rfl⟩
  · rename_i hc
    refine absurd ⟨hnone, hsl, hbid ▸ hbs.trans hs, ⟨P, env, ?_, ?_, hcheck.1, henv, hcheck.2⟩,
      fun a ha => ?_⟩ hc
    · change L.node.fg.blocks (parentRoot ep.genesisRoot it.parent) = some P
      rw [hpar, FGProjection.Calls.parentRoot_parentRef, hdP]
      exact hP
    · rw [hpp]
      cases hpp : h.parentPayload with
      | none => exact Or.inl rfl
      | some q =>
        obtain ⟨-, -, hq⟩ := hreadyh q hpp
        refine Or.inr (congrArg some ?_)
        rw [hq, hdP]
        rfl
    · rw [hatts] at ha
      have ha' : a ∈ L.node.fg.atts := (List.mem_filter.mp ha).1
      exact ((attOk_iff _ _).mp ((attsSeen_iff L).mp hatt a ha')).1

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

/-- A released object of at most one candidate has its recording logged by the release. -/
theorem recordOwnLog_sub_releaseAllLog (y : V) (d : Option Duty) (nd : EngineNode ep E)
    {cs : List (Model.protoOf (epbsFamily ep) E).Object} (hcs : cs.length ≤ 1) {o}
    (ho : o ∈ (Model.releaseAll _ ρ.hash (ρ.ownKey y) nd cs).2) :
    ∀ e ∈ (recordOwnLog nd.st o (Model.digests ρ.hash o) d).2,
      e ∈ (releaseAllLog ρ y d nd cs).2 := by
  intro e he
  match cs, hcs with
  | [], _ => cases ho
  | [c], _ =>
    unfold Model.releaseAll at ho
    unfold releaseAllLog
    split at ho
    · rename_i hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      have hoc : o = c := by
        simpa [Model.releaseAll] using ho
      subst hoc
      exact List.mem_append_left _ he
    · cases ho

/-- The recording of an object released by a propose duty is logged by the duty. -/
theorem dutyStepLog_propose_recordOwn (y : V) (nd : EngineNode ep E) (s : Nat) {o}
    (ho : o ∈ (ρ.dutyStep y nd (.propose s)).2) :
    ∀ e ∈ (recordOwnLog (act nd.st (.propose s)).1 o (Model.digests ρ.hash o)
      (some (.propose s))).2, e ∈ (dutyStepLog ρ y nd (.propose s)).2 := by
  intro e he
  rw (config := {transparency := .default}) [ρ.dutyStep_msgs] at ho
  rw (config := {transparency := .default}) [CallLog.dutyStepLog_msgs]
  dsimp only
  split at ho
  · rename_i hsel
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
    refine List.mem_append_right _ ?_
    have hlen : (ρ.signedMsgs y (.propose s) (act nd.st (.propose s)).2).length ≤ 1 := by
      rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq]
      split <;> exact (List.length_filterMap_le _ _).trans
        (FGProjection.Calls.act_propose_length nd.st s)
    erw [actLog_state]
    exact recordOwnLog_sub_releaseAllLog ρ y _ _ hlen ho e he
  · cases ho

end Engine

end CallLog

section Event

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

omit [DecidableEq V] in
/-- The slot-start time `4 ΔAC s` of slot `s > 0` runs the tick duty, then the propose duty of
`s`, then duties none of which proposes. -/
theorem duties_slotStart (E : Env V) (s : Nat) (hs : 0 < s) :
    ∃ rest, (Model.protoOf (epbsFamily ep) E).duties (4 * E.ΔAC * s) =
      .tick (4 * E.ΔAC * s) :: .propose s :: rest ∧ ∀ s', Duty.propose s' ∉ rest := by
  have hΔ : 0 < E.ΔAC := E.ΔAC_pos
  have h4 : (0 : Int) < 4 * E.ΔAC := by linarith
  have ht0 : 4 * E.ΔAC * (s : Int) > 0 := Int.mul_pos h4 (by exact_mod_cast hs)
  have htm : 4 * E.ΔAC * (s : Int) % (4 * E.ΔAC) = 0 := Int.mul_emod_right _ _
  obtain ⟨rest, hd, hn⟩ := duties_propose (ep := ep) E ht0 htm
  have hq : (4 * E.ΔAC * (s : Int) / (4 * E.ΔAC)).toNat = s := by
    rw [Int.mul_ediv_cancel_left _ h4.ne']; simp
  rw [hq] at hd
  exact ⟨rest, hd, hn⟩

/-- A proposal reads only earlier items and non-genesis envelopes. A restart at the
same time leaves the seen list alone. -/
theorem proposal_read_guards (hv : (epbsSystem ep V).Valid r) {i s : Nat} {v : V}
    (hs : 0 < s) (htick : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s)))
    {it : Item (Fintype.card V)} (hsl : it.slot = s) (args : List (Object (Fintype.card V))) :
    let t := 4 * r.1.ΔAC * (s : Int)
    let nd := r.2.stateBefore i v
    let L := (r.2.dutyStep v ⟨(Model.protoOf (epbsFamily ep) r.1).clock nd.st t
      (Model.mempool r.2.inbox v t), nd.seen⟩ (.tick t)).1.st
    Model.Obj.mk (.signed L.key (.proposer s)) (.item it) args ∉ L.seen ∧
      ∀ e, L.node.ac.holds e → e.root ≠ ep.genesisRoot := by
  intro t nd L
  obtain ⟨rest, hd, -⟩ := duties_slotStart (ep := ep) r.1 s hs
  obtain ⟨hseen, henv, -⟩ := proposal_read_fields hv htick (ds₁ := [.tick t])
    (s := s) (ds₂ := rest) hd
  change L.seen = _ at hseen
  change L.node.ac.envelopes = _ at henv
  constructor
  · rw [hseen]
    let o : Object (Fintype.card V) := .mk (.signed L.key (.proposer s)) (.item it) args
    have ht : t = 4 * r.1.ΔAC * ((s - 1 + 1 : Nat) : Int) := by
      rw [show s - 1 + 1 = s by omega]
    have hbefore := events_before_slotStart r hv (s := s - 1) ht htick
    suffices ∀ m ≤ i, o ∉ (Reads.atCut r v m).seen from this i le_rfl
    intro m
    induction m with
    | zero => intro _ h; cases h
    | succ j ih =>
      intro hj h
      by_cases hn : ∀ ev, r.2.events[j]? = some ev → ev.node ≠ v
      · rw [(atCut_succ_other (r := r) v hn).1] at h
        exact ih (by omega) h
      push Not at hn
      obtain ⟨ev, he, hv'⟩ := hn
      by_cases hp : ev.phase = 0
      · cases ev with
        | restart y u =>
          change y = v at hv'
          subst y
          unfold Reads.atCut at h
          rw [r.2.stateBefore_succ he] at h
          simp only [Model.Run.step, Function.update_self] at h
          exact ih (by omega) h
        | _ => contradiction
      have hlt := hbefore j hj ev he hv' hp
      have hjl := (List.getElem?_eq_some_iff.mp he).1
      have htime := (key_time_queuedHeads r hv v (Nat.succ_le_of_lt hjl)).2.2.1
      rw [show r.2.cutTime (j + 1) = ev.time by simp only [Model.Run.cutTime, he]] at htime
      have hb := slot_le_of_lt (Reads.atCut r v (j + 1)) (c := s - 1) (htime.trans_lt hlt)
      exact seen_not_future hv v (j + 1) o h (.inr (.inr ⟨it, rfl,
        hb.trans_lt (by omega)⟩))
  · rintro e ⟨u, hu⟩
    rw [henv] at hu
    obtain ⟨j, -, ha⟩ := envelope_admitted hv v (m := i) (P := e) ⟨u, hu⟩
    exact envelope_root_ne_of_sendOrAdmit hv ha

/-- **The log of a slot-start tick**: the tick duty's log, then the propose duty's, then the
rest. -/
theorem eventLog_slotStart {i : Nat} {v : V} {s : Nat} (hs : 0 < s)
    (htick : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s)))
    (haw : r.1.awake v (4 * r.1.ΔAC * s) = true) :
    let t : Time := 4 * r.1.ΔAC * s
    let start : CallLog.EngineNode ep r.1 :=
      ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
        (Model.mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩
    let A := CallLog.dutyStepLog r.2 v start (.tick t)
    ∃ g, eventLog r v i = A.2 ++ ((CallLog.dutyStepLog r.2 v A.1.1 (.propose s)).2 ++ g) := by
  intro t start A
  obtain ⟨rest, hd, -⟩ := duties_slotStart (ep := ep) r.1 s hs
  obtain ⟨g, hg⟩ : ∃ g, eventLog r v i = (CallLog.runDutiesLog r.2 v start
      ((Model.protoOf (epbsFamily ep) r.1).duties t)).2 ++ g := by
    unfold eventLog
    rw [htick]
    simp only [ite_true]
    unfold CallLog.tickLog
    simp only [haw, ite_true]
    exact ⟨_, rfl⟩
  have hR : (CallLog.runDutiesLog r.2 v start ((Model.protoOf (epbsFamily ep) r.1).duties t)).2 =
      A.2 ++ ((CallLog.dutyStepLog r.2 v A.1.1 (.propose s)).2 ++
        (CallLog.runDutiesLog r.2 v (CallLog.dutyStepLog r.2 v A.1.1 (.propose s)).1.1
          rest).2) := by
    rw [hd]
    exact (CallLog.runDutiesLog_cons' r.2 v start _ _).trans
      (congrArg (A.2 ++ ·) (CallLog.runDutiesLog_cons' r.2 v A.1.1 _ _))
  rw [hR] at hg
  simp only [List.append_assoc] at hg
  exact ⟨_, hg⟩

/-- **An item released at a slot-start tick is released by the propose duty**, run after the
clock and the tick duty; the node is awake. -/
theorem released_item_dutyStep {i : Nat} {v : V} {s : Nat} (hpos : 0 < s)
    (htick : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s)))
    {o : Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i)
    {it : Item (Fintype.card V)} (hm : o.msg = .item it) :
    let t : Time := 4 * r.1.ΔAC * s
    let start : CallLog.EngineNode ep r.1 :=
      ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
        (Model.mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩
    r.1.awake v t = true ∧
      o ∈ (r.2.dutyStep v (r.2.dutyStep v start (.tick t)).1 (.propose s)).2 := by
  intro t start
  have ho' : o ∈ (r.2.tick (r.2.stateBefore i v) v t).2 := by
    change o ∈ r.2.releasesAt i at ho
    simpa only [Model.Run.releasesAt, htick] using ho
  have haw : r.1.awake v t = true := by
    cases h : r.1.awake v t
    · rw [r.2.tick_of_asleep _ v t h] at ho'; cases ho'
    · rfl
  refine ⟨haw, ?_⟩
  obtain ⟨rest, hd, hn⟩ := duties_slotStart (ep := ep) r.1 s hpos
  rw [r.2.tick_of_awake _ v t haw] at ho'
  have hO : FGProjection.Calls.OutAc start.st := FGProjection.Calls.outAc_iff.mpr
    fun c hc => (Family.outboxAC_iff _).mp (Family.outboxAC_atCut r v i) c hc
  have hO₂ := (FGProjection.Calls.dutyStep_queues r.2 v (.tick t) start hO).1
  have hO₃ := (FGProjection.Calls.dutyStep_queues r.2 v (.propose s) _ hO₂).1
  change o ∈ (r.2.runDuties v start ((Model.protoOf (epbsFamily ep) r.1).duties t)).2 ++ _ at ho'
  rw [hd] at ho'
  rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.runDuties_cons] at ho'
  rcases List.mem_append.mp ho' with ho' | ho'
  · rcases List.mem_append.mp ho' with ho' | ho'
    · exact (FGProjection.Calls.dutyStep_items r.2 v (.tick t) (fun _ h => by cases h) start hO
        o ho' it hm).elim
    · rcases List.mem_append.mp ho' with ho' | ho'
      · exact ho'
      · exact (FGProjection.Calls.runDuties_items r.2 v rest
          (fun d hd s' h => hn s' (h ▸ hd)) _ hO₃ o ho' it hm).elim
  · exact (FGProjection.Calls.gossip_items r.2 _ _ t o ho' it hm).elim

/-- **A proposer accepts its own block at the proposal tick.** The block `B` proposed
at event `i`, of slot `s > 0`, is accepted by its proposer at event `i`, by an own block call of
the propose duty of `s`, at index `p` of the event's log. -/
theorem proposed_own_accept (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) (hs0 : 0 < B.slot) :
    let y := r.2.key B.proposer
    AcceptAt r y i B ∧ ∃ (p : Nat) (e : LogEntry (params (r.2.stateBefore i y).st))
      (o : Object (Fintype.card V)), (eventLog r y i)[p]? = some e ∧
      e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) := by
  intro y
  classical
  obtain ⟨htick, o, ho, it, hm, ha, hBeq⟩ := hB
  set v := r.2.key B.proposer with hv'
  set s := B.slot with hs'
  set t : Time := 4 * r.1.ΔAC * s with ht'
  have hown : r.2.ownKey v = B.proposer := r.2.key.symm_apply_apply _
  have hsl : it.slot = s := (congrArg Goldilocks.Block.slot hBeq).symm
  obtain ⟨htime, ⟨args, hmem, hobj⟩, -, -, hQ⟩ := released_item_propose_read hs0 htick ho hm
  obtain ⟨haw, hrel⟩ := released_item_dutyStep hs0 htick ho hm
  let start : CallLog.EngineNode ep r.1 :=
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
      (Model.mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩
  let mid := (r.2.dutyStep v start (.tick t)).1
  let L := mid.st
  have hkey : L.key = r.2.ownKey v := (dutyStep_key r.2 v start (.tick t)).trans (atCut_key r v i)
  have hatt : AttsSeen L := hQ AttsSeen (fun U d h => h.act d) (fun U o ds h => h.recordOwn o ds)
    (fun U u tx h => (attsSeen_iff _).mpr ((attsSeen_iff U).mp h)) (attsSeen_atCut r v i)
  obtain ⟨s', hss'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hts : t = 4 * r.1.ΔAC * ((s' + 1 : Nat) : Int) := by rw [ht', hss']
  obtain ⟨hLS, hNC⟩ := Family.lockSlot_proposalRead r hv (s := s') hts htick
  change AC.LockSlot (sp := params L) s' L.node at hLS
  change AC.NodeChain (sp := params L) L.node at hNC
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hNC
  have hF : L.node.fg.F ∈ L.node.fg.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hslot : (params L).slot L.time = s := by
    rw [htime, hss']; exact Family.slot_slotStart L s'
  have hko : o = .mk (.signed L.key (.proposer s)) (.item it) args := by
    rw [hobj, hkey]
    change Model.Obj.mk (.signed _ (Role.proposer it.slot)) _ _ = _
    rw [hsl]
    rfl
  have hds : (Model.digests r.2.hash o).lookup it = some (r.2.hash it) :=
    (CallLog.dsFor_iff _ _ _).mp (CallLog.dsFor_digests o o (CallLog.mem_parts_self o)) it hm
  have hbeacon : it.beacon ep.genesisRoot (r.2.hash it) L.key = B := by
    rw [hkey, hown]; exact hBeq.symm
  set O : Object (Fintype.card V) := .mk (.signed L.key (.proposer s)) (.item it) args with hO
  subst hko
  -- the event's log and the proposal read's store
  obtain ⟨g, hg⟩ := eventLog_slotStart (r := r) hs0 htick haw
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp htick).1
  rcases CallLog.ingestLog_own_proposal L s hslot hF hatt hmem
    (proposal_read_guards hv hs0 htick hsl args) (Model.digests r.2.hash O)
    hds (.own (some (.propose s)) O true) with hstored | ⟨e, he, acc, hc⟩
  · exfalso
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hstored
    rw [hbeacon] at hX
    have hXr : X.root = B.root := Goldilocks.Store.Reachable.blocks_root hr hX
    have hXt : X ∈ L.node.fg.tree := by
      change L.node.fg.blocks X.root = some X
      rw [hXr]; exact hX
    have hXs : X.slot ≤ s' := (AC.lockSlot_iff.mp hLS).1 X hXt
    -- the proposal read's store is the tick duty's replay, below the next cut's store
    let A := CallLog.dutyStepLog r.2 v start (.tick t)
    have hfg : fgBeforeCall r v i A.2.length = L.node.fg := by
      have hrep := dutyStepLog_replay r.2 v start (.tick t)
      have hL : A.1.1.st = L := by
        change (CallLog.dutyStepLog r.2 v start (.tick t)).1.1.st = _
        rw [CallLog.dutyStepLog_state]
      rw [← hL]
      unfold fgBeforeCall
      rw [hg, List.take_left]
      convert hrep using 2
      case e'_4 => rfl
      funext st x
      rcases x with ⟨o', c, pre, post⟩
      cases c with
      | ac ℓ => rfl
      | fg l =>
        cases l with
        | block B accepted => cases accepted <;> rfl
        | attest B a => rfl
        | attestation a => rfl
    have hX1 : X ∈ (Reads.atCut r v (i + 1)).node.fg.tree :=
      (fgBeforeCall_tree_bounds (r := r) v i A.2.length).2 (hfg ▸ hXt)
    have hg0 : B.root ≠ ep.genesisRoot := by
      rw [hBeq]
      change Wire.taggedRoot ep.genesisRoot (r.2.hash it) ≠ ep.genesisRoot
      unfold Wire.taggedRoot
      split <;> omega
    have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
    have hXf : X ∈ (r.2.stateBefore r.2.events.length v).st.node.fg.tree :=
      fg_blocks_mono hv v (show i + 1 ≤ r.2.events.length by omega) hX1
    rcases FGProjection.RunCuts.final_block_prov r hn hXf with hgen | hwX
    · apply hg0
      rw [← hXr, hgen]
      rfl
    have hwB : WireProposal ep r B :=
      ⟨v, t, O, Or.inl ⟨i, Or.inl htick, ho⟩, O,
        (by rw [hO]; exact List.mem_cons_self), it, hm, ha, hBeq⟩
    have heq := Family.wire_proposal_unique r hv hnc hwX hwB hXr
    have hle : B.slot ≤ s' := by rw [← heq]; exact hXs
    omega
  · rw [hbeacon] at hc
    obtain ⟨k, L', hrec⟩ := CallLog.recordOwnLog_item (act L (.propose s)).1 O
      (Model.digests r.2.hash O) (some (.propose s))
    have hmem' : e ∈ (CallLog.recordOwnLog (act L (.propose s)).1 O
        (Model.digests r.2.hash O) (some (.propose s))).2 := by
      rw [hrec]; exact List.mem_append_left _ he
    have he₁ := CallLog.dutyStepLog_propose_recordOwn r.2 v mid s hrel e hmem'
    have he₂ : e ∈ eventLog r v i := by
      rw [hg]
      refine List.mem_append_right _ (List.mem_append_left _ ?_)
      rw [CallLog.dutyStepLog_state]
      exact he₁
    have horig := CallLog.ingestLog_origin _ _ _ _ e he
    cases acc with
    | false => exact (own_call_not_refused hv he₂ horig hc).elim
    | true =>
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he₂
      exact ⟨⟨hil, e, he₂, hc⟩, p, e, _, hp, horig, hc⟩

/-- **An honest proposer accepts its own block at the proposal tick** (`proposed_own_accept`). -/
theorem proposal_own_accept (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hs0 : 0 < B.slot) :
    let y := r.2.key B.proposer
    AcceptAt r y i B ∧ ∃ (p : Nat) (e : LogEntry (params (r.2.stateBefore i y).st))
      (o : Object (Fintype.card V)), (eventLog r y i)[p]? = some e ∧
      e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) :=
  proposed_own_accept hv hnc hB.1 hs0

/-- **An honest proposer holds its own block after the proposal tick.** The block `B` proposed
at event `i`, of slot `s > 0`, is in its proposer's tree at the cut after the event. -/
theorem proposal_held_after (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hs0 : 0 < B.slot) :
    B ∈ (Reads.atCut r (r.2.key B.proposer) (i + 1)).node.fg.tree :=
  Family.accept_tree hv (proposal_own_accept hv hnc hB hs0).1

end Event

end Consensus.EpbsGoldilocks

end
