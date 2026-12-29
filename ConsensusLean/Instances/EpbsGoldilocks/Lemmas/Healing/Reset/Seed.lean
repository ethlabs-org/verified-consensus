module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

/-! # The logged proposal call

The event of an honest proposal logs the AC `.proposal` call that made it, on the state that the
proposal duty reads (`proposal_call_logged`). The parent of the proposal is the head that this call
returns, and its payload is the attestations of that store for this head
(`proposal_parent_logged`). A logged signature is the client's answer on the store before its
attempt (`signAt_attest`). -/

namespace Consensus.EpbsGoldilocks

open Family Goldilocks Model

variable {ep : EpbsParams} {p : Model.Public}

/-- Roots are injective on a store's tree. -/
private theorem root_injOn {P : Goldilocks.Params} {ACP : Type} (st : Store P ACP) :
    Set.InjOn Block.root st.tree := by
  intro X hX Y hY h
  change st.blocks X.root = some X at hX
  change st.blocks Y.root = some Y at hY
  rw [h, hY] at hX
  exact (Option.some.inj hX).symm

set_option backward.isDefEq.respectTransparency false in
private theorem act_proposal_parent_payload (L : Local ep p) (s : Nat)
    (hF : L.node.fg.F ∈ L.node.fg.tree)
    {it : Wire.Item p.n} {args : List (Wire.Object p.n)}
    (hmem : (Model.Msg.item it, args) ∈ (Family.act L (.propose s)).2) :
    ∃ choice h Pr, (Node.acProposal L.node L.time).2.2 = some (choice, h) ∧
      Pr ∈ L.node.fg.tree ∧ eraseBlock Pr = choice.head ∧
      Wire.parentRoot ep.genesisRoot it.parent = Pr.root ∧
      it.atts = L.node.fg.proposalAttestations choice.head := by
  classical
  unfold Family.act at hmem
  dsimp only at hmem
  split at hmem
  · cases hmem
  rename_i choice h hc
  have hit := (Prod.mk.inj (List.mem_singleton.mp hmem)).1
  cases hit
  let Φ := eraseFrame (Node.frame L.node)
  have hproposal : (AC.proposal (params L) (eraseState L.node.ac) Φ L.time).2 =
      some (choice, h) := hc
  have hinj : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    rw [root_injOn _ hB.1 hC.1 he]
  obtain ⟨_, _, hp, _⟩ := AC.proposal_parent_ready (params L) _ _ _ hinj (Prod.ext rfl hproposal)
  obtain ⟨Pr, hPr, hp⟩ : ∃ Pr ∈ L.node.fg.tree, eraseBlock Pr = choice.head := by
    rcases hp with ⟨Pr, hPr, h⟩ | he
    · exact ⟨Pr, hPr.1, h⟩
    · exact ⟨L.node.fg.F, hF, he.symm⟩
  refine ⟨choice, h, Pr, hc, hPr, hp, ?_, rfl⟩
  rw [FGProjection.Calls.parentRoot_parentRef, ← hp]
  rfl

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

set_option backward.isDefEq.respectTransparency false in
private theorem proposed_parent_payload_at_read {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) (hpos : 0 < B.slot) :
    let t : Time := 4 * r.1.ΔAC * B.slot
    let y := r.2.key B.proposer
    let P := protoOf (epbsFamily ep) r.1
    let nd := r.2.stateBefore i y
    let L := (r.2.dutyStep y ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩ (.tick t)).1.st
    L.node.fg.F ∈ L.node.fg.tree →
    ∃ choice h Pr, (Node.acProposal L.node t).2.2 = some (choice, h) ∧
      Pr ∈ L.node.fg.tree ∧ eraseBlock Pr = choice.head ∧ B.parent = some Pr.root ∧
      B.fgPayload = L.node.fg.proposalAttestations choice.head := by
  intro t y P nd L hF
  obtain ⟨htick, o, ho, it, hm, _, hbeacon⟩ := hB
  obtain ⟨ht, ⟨args, hmem, _⟩, _, _, _⟩ := released_item_propose_read hpos htick ho hm
  obtain ⟨choice, h, Pr, hc, hPr, hd, hparent, hpay⟩ :=
    act_proposal_parent_payload L B.slot hF hmem
  refine ⟨choice, h, Pr, ?_, hPr, hd, ?_, ?_⟩
  · change L.time = t at ht
    rw [← ht]; exact hc
  · exact (congrArg Block.parent hbeacon).trans (congrArg some hparent)
  · exact (congrArg Block.fgPayload hbeacon).trans hpay

set_option backward.isDefEq.respectTransparency false in
private theorem tick_proposal_log {i s : Nat} {y : V}
    (he : r.2.events[i]? = some (.tick y (slotStart r s)))
    (hwake : r.1.awake y (slotStart r s) = true)
    (hsel : r.2.ownKey y ∈ r.2.sel (.proposer s))
    (hds : (protoOf (epbsFamily ep) r.1).duties (slotStart r s) =
      [.tick (slotStart r s), .propose s, .receive (slotStart r s), .release, .attest, .retry]) :
    let t := slotStart r s
    let P := protoOf (epbsFamily ep) r.1
    let nd := r.2.stateBefore i y
    let start : CallLog.EngineNode ep r.1 :=
      ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩
    let a := CallLog.dutyStepLog r.2 y start (.tick t)
    ∃ log, eventLog r y i = a.2 ++ (CallLog.actLog a.1.1.st (.propose s)).2 ++ log := by
  intro t P nd start a
  unfold eventLog
  rw [he]
  simp only [↓reduceIte]
  unfold CallLog.tickLog
  dsimp only
  rw [ite_eq_left hwake, hds, CallLog.runDutiesLog_cons r.2 y start]
  dsimp only
  rw [CallLog.runDutiesLog_cons r.2 y a.1.1]
  dsimp only
  have hb : ∃ log, (CallLog.dutyStepLog r.2 y a.1.1 (.propose s)).2 =
      (CallLog.actLog a.1.1.st (.propose s)).2 ++ log := by
    unfold CallLog.dutyStepLog
    dsimp only
    rw [ite_eq_left (show r.2.ownKey y ∈ r.2.sel (P.role (.propose s)) from hsel)]
    exact ⟨_, rfl⟩
  obtain ⟨log, hlog⟩ := hb
  simp only [hlog, List.append_assoc]
  exact ⟨_, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The logged proposal call of an honest proposal.** The proposing event logs, at the index
right after its `.tick` duty, the AC `.proposal` call on the proposal read: it reads that
state's AC state and frame, and the FG store before it is the read's store. -/
theorem proposal_call_logged {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hpos : 0 < B.slot) :
    let y := r.2.key B.proposer
    let L := proposalRead ep r i y (slotStart r B.slot)
    ∃ pp e, (eventLog r y i)[pp]? = some e ∧
      e.cut = .ac ⟨.proposal, Goldilocks.Node.frame L.node, []⟩ ∧ e.acPre = L.node.ac ∧
      fgBeforeCall r y i pp = L.node.fg := by
  intro y L
  obtain ⟨htick, o, ho, it, hm, -⟩ := hB
  obtain ⟨hwake, hds, hsel⟩ := released_item_propose_selected hpos htick ho hm
  obtain ⟨log, hlog⟩ := tick_proposal_log (s := B.slot) htick hwake hsel hds
  let t := slotStart r B.slot
  let P := protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore i y
  let start : CallLog.EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩
  let a := CallLog.dutyStepLog r.2 y start (.tick t)
  have hL : a.1.1.st = L := by
    change (CallLog.dutyStepLog r.2 y start (.tick t)).1.1.st = L
    rw [CallLog.dutyStepLog_state]
    rfl
  refine ⟨a.2.length, ⟨.duty (.propose B.slot),
    .ac ⟨.proposal, Goldilocks.Node.frame L.node, []⟩, L.node.ac,
    (Goldilocks.Node.acProposal L.node L.time).1.ac⟩, ?_, rfl, rfl, ?_⟩
  · rw [hlog, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rw [hL]
    unfold CallLog.actLog
    dsimp only
    split <;> simp [CallLog.entries, Goldilocks.Node.acProposal]
  · unfold fgBeforeCall Reads.atCut
    rw [hlog, List.append_assoc, List.take_left]
    have h := dutyStepLog_replay r.2 y start (.tick t)
    rw [CallLog.dutyStepLog_state] at h
    have hs : start.st.node.fg = (r.2.stateBefore i y).st.node.fg := rfl
    rw [hs] at h
    convert h using 2
    case e'_3 => rfl
    funext st e
    rcases e with ⟨o, c, pre, post⟩
    cases c with
    | ac ℓ => rfl
    | fg l =>
      cases l with
      | block B accepted => cases accepted <;> rfl
      | attest B a => rfl
      | attestation a => rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The parent of an honest proposal is the head of its logged proposal call**: the
proposing event logs a `.proposal` call returning a duty head, and the proposal's parent is a
block of the store before that call whose erasure is the head. The FG payload is that store's
proposal attestations for the head as the walk returns it (erased), which can differ from those
for the stored parent in the on-chain filter. -/
theorem proposal_parent_logged {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hpos : 0 < B.slot) :
    let y := r.2.key B.proposer
    ∃ pp e ℓ choice h Pr, (eventLog r y i)[pp]? = some e ∧ e.cut = .ac ℓ ∧
      ℓ.call = .proposal ∧
      ((epbsAC (Family.params (Reads.atCut r y i))).proposal e.acPre ℓ.frame
        (evtTime r i)).2 = some (choice, h) ∧
      Pr ∈ (fgBeforeCall r y i pp).tree ∧ eraseBlock Pr = choice.head ∧
      B.parent = some Pr.root ∧
      B.fgPayload = (fgBeforeCall r y i pp).proposalAttestations (eraseBlock Pr) := by
  intro y
  obtain ⟨pp, e, he, hc, hpre, hfg⟩ := proposal_call_logged hB hpos
  have hreach := reachable_fgBeforeCall (r := r) y i pp
  have hF := (Store.cache_invariants _ _ _ _ hreach).1
  rw [hfg] at hF
  obtain ⟨choice, h, Pr, hch, hPr, hd, hparent, hpay⟩ :=
    proposed_parent_payload_at_read hB hpos hF
  have hti : evtTime r i = slotStart r B.slot := evtTime_of_getElem hB.1
  refine ⟨pp, e, _, choice, h, Pr, he, hc, rfl, ?_, hfg ▸ hPr, hd, hparent, ?_⟩
  · rw [hpre, hti]
    exact hch
  · rw [hfg, hd]
    exact hpay

open Goldilocks in
/-- An erased head that is not itself the held block carries nothing on its chain: the store
holds the raw block at that root, so the erased block is not in the tree. -/
theorem not_onChain_erase_of_ne {sp : Goldilocks.AC.ACParams}
    {st : Store sp.toParams (epbsAC sp).Payload} {Pr : Beacon sp.n} {row}
    (hPr : Pr ∈ st.tree) (hne : eraseBlock Pr ≠ Pr) : ¬ st.OnChain (eraseBlock Pr) row := by
  rintro ⟨X, hX, hanc, -⟩
  have hmem : eraseBlock Pr ∈ st.tree := by
    by_cases he : X = eraseBlock Pr
    · exact he ▸ hX
    · exact (Anc.mem hanc he).2
  change st.blocks Pr.root = some (eraseBlock Pr) at hmem
  change st.blocks Pr.root = some Pr at hPr
  rw [hPr] at hmem
  exact hne (Option.some.inj hmem).symm

open Goldilocks in
/-- A logged signature is the client's answer on the store before its attempt. -/
theorem signAt_attest {x : V} {k : Nat} {a : FG.Att (Fintype.card V)} (hs : SignAt r x k a) :
    ∃ q < (eventLog r x k).length, ∃ B Λ', (fgBeforeCall r x k q).attest
      (Reads.atCut r x k).node.record (Reads.atCut r x k).key B = some (a, Λ') := by
  obtain ⟨q, Φ, E, -, ⟨e, he, hc⟩, hfg, -⟩ := signAt_report hs
  have hans := attest_entry_answer he hc
  rw [hfg] at hans
  cases hx : (fgBeforeCall r x k q).attest (Reads.atCut r x k).node.record
    (Reads.atCut r x k).key E with
  | none => rw [hx] at hans; cases hans
  | some z =>
    rw [hx] at hans
    obtain ⟨a', Λ'⟩ := z
    simp only [Option.map_some] at hans
    obtain rfl := Option.some.inj hans
    exact ⟨q, by have := (List.getElem?_eq_some_iff.mp he).1; omega, E, Λ', hx⟩

end Consensus.EpbsGoldilocks
