module
public import ConsensusLeanTest.Layers.Slots.EpbsMoments
public import ConsensusLeanTest.Layers.Slots.EpbsSent
public import ConsensusLeanTest.Layers.Slots.EpbsSettled
import ConsensusLeanTest.Layers.Slots.StoreViable
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # What the proposer of an ePBS slot reads

A node proposes at the first tick of its slot, right after the call of this tick. This call does
nothing at the start of a slot, and the node takes no message in between. So it reads what it had
before the tick (`proposal_reads`), and this is what the level reads at this time (`atTick_eq`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Family Model Wire

section
variable {ep : EpbsParams} {p : Public}

/-- At a tick, recording an own wrapper changes nothing of the node. -/
private theorem wrapper_node {L : Local ep p} (ha : L.atTick = true) {o : Wire.Object p.n} (hw : Forwarding o) (ds : List (Wire.Item p.n × Nat)) :
    (recordOwn L o ds).node = L.node ∧ (recordOwn L o ds).atTick = true := by
  have hi : ∀ i, o.msg ≠ .item i := by
    obtain ⟨_, h | ⟨_, h⟩⟩ := hw <;> rw [h] <;> exact fun _ h => nomatch h
  rw [recordOwn_of_atTick ha, noteProposals_of_not_item L o ds hi, ingest_of_forwarding L ds hw]
  exact ⟨(release_fields L).2.1, (release_fields L).2.2.2.trans ha⟩
end

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The proposer reads the state before its tick**, with its mempool as input. -/
theorem proposal_reads (hv : (epbsSystem ep V).Valid r) {v : V} {i s : Nat} {t : Time} (ht : t = 4 * r.1.ΔAC * (s + 1 : Nat)) :
    ∃ x, (proposalRead ep r i v t).node = (withInput (Reads.atCut r v i).node x : NodeSt ep (Model.pubOf r.1) (card_pos v)) := by
  have hfine := fine_atCut hv v i (T := r.2.horizon) (show r.2.ExecutionValid from hv).toStructuralValid.horizon_nonneg fun k _ hk => (Family.cutTime_succ_mem hv hk).2
  let nd := r.2.stateBefore i v
  let P : Local ep (pubOf r.1) := (protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t)
  have hout : P.outbox = [] := outbox_nil_atCut r hv v i
  have hts : t = (Family.params P).ts ((Family.params P).slot t) := by
    rw [show (Family.params P).slot t = s + 1 from ht ▸ slot_slotStart P s]; exact ht
  have her : eraseState P.node.ac = P.node.ac := (hfine.quiet (A' := P.node.ac) ⟨_, _, rfl⟩ fun _ h => h).erased
  have hem : (epbsAC (Family.params P)).step P.key P.node.ac (Goldilocks.Node.frame P.node) t .tick = (P.node.ac, []) := by
    refine (AC.tick_slotStart _ _ _ hts : _ = (eraseState P.node.ac, [])).trans ?_
    rw [her]; rfl
  let Q (L : Local ep (pubOf r.1)) : Prop := (L.node : NodeSt ep (pubOf r.1) (card_pos v)) = P.node ∧ L.atTick = true
  have hact : Q (act P (.tick t)).1 := by
    refine ⟨?_, rfl⟩
    change (⟨P.node.fg, ((epbsAC (Family.params P)).step P.key P.node.ac (Goldilocks.Node.frame P.node) t .tick).1, P.node.record⟩ : NodeSt ep (pubOf r.1) (card_pos v)) = P.node
    rw [hem]
  suffices h : Q (r.2.dutyStep v ⟨P, nd.seen⟩ (.tick t)).1.st from ⟨_, h.1⟩
  rw (config := { transparency := .default }) [r.2.dutyStep_msgs]
  split
  swap
  · exact ⟨rfl, rfl⟩
  refine releaseAll_invariant Q _ _ ⟨(act P (.tick t)).1, nd.seen⟩ _ (fun L o ds ho hL => ?_) hact
  obtain ⟨m, cs, hc, -, -, rfl⟩ := r.2.mem_signedMsgs.mp (mem_releaseAll ho)
  obtain ⟨f, -, hf⟩ : ∃ f ∈ _, forwardCandidate f = (m, cs) := by
    refine List.mem_map.mp ((List.mem_append.mp hc).resolve_left fun hc => ?_)
    change _ ∈ P.outbox ++ _ at hc
    simp only [hout, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
    change _ ∈ List.map _ ((epbsAC (Family.params P)).step P.key P.node.ac (Goldilocks.Node.frame P.node) t .tick).2 at hc
    rw [hem] at hc
    cases hc
  have hw := forwardCandidate_msg f
  rw [hf] at hw
  obtain ⟨hn, ha⟩ := wrapper_node hL.2 (o := .mk _ m cs) hw ds
  exact ⟨hn.trans hL.1, ha⟩

/-! ## What a proposal holds -/

/-- **The frame of a node** has a block that may be the head, and its blocks say on which side of their parent they are. -/
theorem Fine.extendable {sp : Goldilocks.AC.ACParams} {T : Time} {A : State sp.n} {st : Goldilocks.Store sp.toParams (Header sp.n)} (h : Fine T A st) : Extendable A st.toFrame := by
  obtain ⟨W, hW, hFW, hv⟩ := Goldilocks.Store.hasViable h.reach
  exact ⟨Goldilocks.Store.frame_realization _ _ _ _ h.reach, ⟨W, ⟨hW, hFW, hv⟩, Goldilocks.Anc.restrict .refl hFW⟩,
    fun B hB C hC => h.pays B hB.1 C hC.1, fun B hB C hC => h.ready B hB.1 C hC.1⟩

/-- Today's node reads the frame of its store as it is. -/
theorem Fine.frame {sp : Goldilocks.AC.ACParams} {T : Time} {A : State sp.n} {st : Goldilocks.Store sp.toParams (Header sp.n)} (h : Fine T A st) : eraseFrame st.toFrame = st.toFrame := by
  have ok := Goldilocks.Store.frame_realization _ _ _ _ h.reach
  exact eraseFrame_eq (fun B hB => h.plain B hB.1) ok.rooted.1 ok.viableHeads_subset

/-- What the propose duty sends. -/
private theorem sends_item {p : Public} {hn : 0 < p.n} (L : Local ep p) {N : NodeSt ep p hn} {t : Time} (hN : (L.node : NodeSt ep p hn) = N) (ht : L.time = t)
    {A : State p.n} (hA : eraseState N.ac = A) {Φ : Frame p.n} (hΦ : eraseFrame N.fg.toFrame = Φ) (s : Nat) (it : Wire.Item p.n) (cs) (h : (Msg.item it, cs) ∈ (Family.act L (.propose s)).2) :
    let sp := clock ep p hn
    let w := AC.walk sp A Φ t true
    AC.joined sp A t ∧ it.slot = s ∧ parentRoot ep.genesisRoot it.parent = w.2.2.head.root ∧
      it.header.parentPayload = (if w.2.1.status = .full then some w.2.2.head.acPayload.bid.digest else none) ∧ it.header.heads = AC.views sp A Φ t true := by
  classical
  subst hN ht hA hΦ
  let a := AC.proposal (Family.params L) (eraseState L.node.ac) (eraseFrame (Goldilocks.Node.frame L.node)) L.time
  have hr : (Goldilocks.Node.acProposal L.node L.time).2.2 = a.2 := rfl
  simp only [Family.act, hr] at h
  by_cases hj : AC.joined (Family.params L) (eraseState L.node.ac) L.time
  · simp only [a, AC.proposal, hj, not_true_eq_false, ite_false, List.mem_singleton, Prod.mk.injEq, Msg.item.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨hj, rfl, FGProjection.Calls.parentRoot_parentRef _ _, rfl, rfl⟩
  · simp only [a, AC.proposal, hj, not_false_eq_true, ite_true, List.not_mem_nil] at h

private theorem walk_input {sp : Goldilocks.AC.ACParams} (A : State sp.n) (x : Nat) (Φ : Frame sp.n) (t : Time) : (AC.walk sp { A with input := x } Φ t true).2 = (AC.walk sp A Φ t true).2 := by
  unfold AC.walk; rfl

private theorem views_proposer {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n) {t : Time} {s : Nat} (h : sp.slot t = s + 1) : AC.views sp A Φ t true = A.headView Φ s ⊤ := by
  unfold AC.views
  simp only [h, Nat.succ_ne_zero, dite_false, dite_true, ite_true, Nat.add_sub_cancel]

/-- **A proposal of slot `s + 1`** holds what its proposer had before its tick: it is on the head that the walk finds, it lists the votes of slot `s`, and this head is no block with an open payload. -/
theorem proposal_holds (hv : (epbsSystem ep V).Valid r) {v : V} {i s : Nat} (he : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * (s + 1 : Nat))))
    {o : Wire.Object (Fintype.card V)} (ho : o ∈ r.2.releasesAt i) {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it) :
    let sp := paramsOf r v
    let N : NodeSt ep (Model.pubOf r.1) (card_pos v) := (Reads.atCut r v i).node
    let Φ := N.fg.toFrame
    let w := AC.walk sp N.ac Φ (4 * r.1.ΔAC * (s + 1 : Nat)) true
    AC.joined sp N.ac (4 * r.1.ΔAC * (s + 1 : Nat)) ∧ it.slot = s + 1 ∧ parentRoot ep.genesisRoot it.parent = w.2.2.head.root ∧ w.2.1.status ≠ .pending ∧
      it.header.parentPayload = (if w.2.1.status = .full then some w.2.2.head.acPayload.bid.digest else none) ∧ it.header.heads = State.headView N.ac Φ s ⊤ := by
  intro sp N Φ w
  have hfine := fine_atCut hv v i (T := r.2.horizon) (show r.2.ExecutionValid from hv).toStructuralValid.horizon_nonneg fun k _ hk => (Family.cutTime_succ_mem hv hk).2
  obtain ⟨ht, ⟨cs, hact, -⟩, -⟩ := released_item_propose_read (Nat.succ_pos s) he ho hm
  obtain ⟨x, hx⟩ := proposal_reads hv (v := v) (i := i) (s := s) (t := 4 * r.1.ΔAC * (s + 1 : Nat)) rfl
  have h' : Fine (sp := sp) r.2.horizon (withInput N x).ac N.fg := hfine.quiet ⟨_, x, rfl⟩ fun _ h => h
  have key := sends_item (hn := card_pos v) (proposalRead ep r i v (4 * r.1.ΔAC * (s + 1 : Nat))) hx ht h'.erased hfine.frame (s + 1) it cs hact
  obtain ⟨h1, h2, h3, h4, h5⟩ := key
  have hw : (AC.walk sp (withInput N x).ac Φ (4 * r.1.ΔAC * (s + 1 : Nat)) true).2 = w.2 := walk_input (sp := sp) N.ac x Φ _
  have hslot : sp.slot (4 * r.1.ΔAC * (s + 1 : Nat)) = s + 1 := slot_slotStart (Reads.atCut r v i) s
  refine ⟨h1, h2, h3.trans (congrArg (fun y => y.2.head.root) hw), ?_,
    h4.trans (congrArg (fun y => if y.1.status = .full then some y.2.head.acPayload.bid.digest else none) hw), h5.trans (views_proposer _ _ hslot)⟩
  refine proposer_settles hfine.extendable fun B hB => ?_
  rw [hslot]
  exact Nat.lt_succ_of_le ((AC.lockSlot_iff.1 (lockSlot_before_slotStart r hv rfl he)).1 B hB.1)

/-! ## The cut before a tick -/

/-- In a list in which `p` holds first, it holds for the first `countP p` entries. -/
private theorem countP_prefix {α : Type} {p : α → Bool} : ∀ {l : List α}, l.Pairwise (fun a b => p b = true → p a = true) → ∀ {j : Nat} (h : j < l.length), p l[j] = true ↔ j < l.countP p
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, hl, j, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    by_cases ha : p a = true
    · rw [List.countP_cons_of_pos ha]
      rcases j with _ | j
      · exact ⟨fun _ => Nat.succ_pos _, fun _ => ha⟩
      · exact (countP_prefix h2 (Nat.lt_of_succ_lt_succ h)).trans Nat.succ_lt_succ_iff.symm
    · have h0 : l.countP p = 0 := List.countP_eq_zero.2 fun b hb hp => ha (h1 b hb hp)
      rw [List.countP_cons_of_neg ha, h0]
      rcases j with _ | j
      · exact ⟨fun h => absurd h ha, fun h => absurd h (Nat.lt_irrefl _)⟩
      · exact ⟨fun hp => absurd (h1 _ (List.getElem_mem _) hp) ha, fun h => absurd h (Nat.not_lt_zero _)⟩

/-- **The events before the tick of a time** are the first ones. -/
theorem lt_cut (hv : (epbsSystem ep V).Valid r) {T j : Nat} {ev} (he : r.2.events[j]? = some ev) : j < cut r T ↔ ev.time < time r T ∨ ev.time = time r T ∧ ev.phase = 0 := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 he
  have hs := (show r.2.ExecutionValid from hv).toStructuralValid.sorted
  refine (countP_prefix (p := fun e => decide (e.time < time r T ∨ e.time = time r T ∧ e.phase = 0)) (hs.imp fun {a b} hab hb => ?_) hj).symm.trans decide_eq_true_iff
  have hb := of_decide_eq_true hb
  refine decide_eq_true ?_
  rcases hab with h | ⟨h, h'⟩ <;> rcases hb with h2 | ⟨h2, h3⟩
  · exact .inl (h.trans h2)
  · exact .inl (h2 ▸ h)
  · exact .inl (h ▸ h2)
  · exact .inr ⟨h.trans h2, Nat.le_zero.1 (h3 ▸ h')⟩

/-- Events of others change nothing. -/
theorem atCut_quiet {v : V} {i j : Nat} (hij : i ≤ j) (h : ∀ k, i ≤ k → k < j → ∀ ev, r.2.events[k]? = some ev → ev.node ≠ v) : Reads.atCut r v j = Reads.atCut r v i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih => exact (event_other (r := r) (h j hij (Nat.lt_succ_self j))).2.trans (ih fun k h1 h2 => h k h1 (h2.trans (Nat.lt_succ_self j)))

/-- **Before its tick a node has what the level reads** at this time. -/
theorem atTick_eq (hv : (epbsSystem ep V).Valid r) {v : V} {i T : Nat} (he : r.2.events[i]? = some (.tick v (time r T))) : Reads.atCut r v i = Reads.atCut r v (cut r T) := by
  have hx := (show r.2.ExecutionValid from hv).toStructuralValid
  have hi := (List.getElem?_eq_some_iff.1 he).1
  have hle : cut r T ≤ i := not_lt.1 fun h => ((lt_cut hv he).1 h).elim (lt_irrefl _) fun h => absurd h.2 Nat.one_ne_zero
  refine atCut_quiet hle fun k hk hki ev hev hn => ?_
  have hkl := hki.trans hi
  have h1 := (lt_cut (T := T) hv hev).not.1 (not_lt.2 hk)
  have h2 := List.pairwise_iff_getElem.1 hx.sorted k i hkl hi hki
  have ek : r.2.events[k] = ev := Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans hev)
  have ei : r.2.events[i] = .tick v (time r T) := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans he)
  rw [ek, ei] at h2
  rcases h2 with h2 | ⟨h2, h3⟩
  · exact h1 (.inl h2)
  · refine (Nat.ne_of_lt hki) ((hx.nodup.getElem_inj_iff (hi := hkl) (hj := hi)).1 ?_)
    rw [ek, ei]
    cases ev with
    | tick w t => cases hn; exact congrArg _ h2
    | restart w t => exact absurd (.inr ⟨h2, rfl⟩) h1
    | deliver w o t => exact absurd (show 2 ≤ 1 from h3) (by omega)

end Consensus.Layers.Slots.EpbsRun
end
