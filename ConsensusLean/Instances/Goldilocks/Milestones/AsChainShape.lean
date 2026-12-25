module
public import ConsensusLean.Instances.Goldilocks.Milestones.NodeAsChainShape
public import ConsensusLean.Instances.Goldilocks.Spec.Engine.Node

@[expose] public section

/-! # The Goldilocks node as a chain shape

The node of `Spec/Engine/Node`, written as a generic `ChainShape`, so that the theorems about
chain shapes apply to it. The proofs and the statement `MeetsObligations` read this file;
the headlines read `Family.lean` instead, and `Lemmas/Obligations/Family.lean` proves that both
are the same protocol. The simulation statements (`Lemmas/Simulation/Interface`) say that every
engine run of `compile (goldilocksShape sp)` is simulated by a `GoldilocksRun` (claims C0.4 kept)
and bind the evidence (G1.5).

The file also states the node functions of `Spec/Engine/Adapter` at the Goldilocks wire format, for
the proofs, with their equations. -/

namespace Consensus.Goldilocks.AsChainShape

open Blocks Shape
open Consensus.Model (Public Key SelSpec Obj Msg)
open AC (ACParams goldilocksAC Vote Payload)

/-! ## The role override of a committee vote -/

/-- Classify historical votes; other bodies retain their duty's signing role.
The population binding leaves all signing to the original duty classifier. -/
def VoteBinding.candidateRole (B : VoteBinding) (n : Nat)
    (_ : ShapeDuty B.Kind) : Msg (Header Info) Body → Option (ShapeRole B.Kind) :=
  match B.participationKind with
  | none => fun _ => none
  | some _ => fun
    | .data (.vote w) => (decodeVote n w).map fun v => B.voteRole v.slot
    | _ => none

/-- Installing the own-role vote permission changes no field of the state other than `mayVote`. -/
theorem VoteBinding.installVote_eq_mayVote (B : VoteBinding) {n : Nat}
    (p : ShapeRole B.Kind → Bool) (a : AC.ACState n) :
    B.installVote p a = { a with mayVote := (B.installVote p a).mayVote } := by
  unfold VoteBinding.installVote
  cases B.participationKind <;> rfl

/-- Resolving the optional override on a poll gives the vote's role for every binding. -/
theorem VoteBinding.candidateRole_poll_vote (B : VoteBinding) {n : Nat} (t : Nat) (v : Vote n) :
    (B.candidateRole n (.poll t) (.data (.vote (encodeVote v)))).getD .poll =
      B.voteRole v.slot := by
  cases hp : B.participationKind with
  | none => simp [VoteBinding.candidateRole, VoteBinding.voteRole, hp]
  | some k =>
    simp [VoteBinding.candidateRole, VoteBinding.voteRole, hp, decodeVote, encodeVote, v.val.isLt]

/-- Non-vote poll bodies retain the poll role for every binding. -/
theorem VoteBinding.candidateRole_poll_nonvote (B : VoteBinding) (n t : Nat) (b : Body)
    (h : ∀ w, b ≠ .vote w) :
    (B.candidateRole n (.poll t) (.data b)).getD .poll = .poll := by
  cases b with
  | vote w => exact False.elim (h w rfl)
  | att a => cases hp : B.participationKind <;> simp [VoteBinding.candidateRole, hp]
  | relay => cases hp : B.participationKind <;> simp [VoteBinding.candidateRole, hp]
  | forward time => cases hp : B.participationKind <;> simp [VoteBinding.candidateRole, hp]
  | voteForward time w => cases hp : B.participationKind <;> simp [VoteBinding.candidateRole, hp]

/-- Committee initialization installs the supplied own-role permission. -/
theorem VoteBinding.installVote_mayVote (B : VoteBinding) (h : B.participationKind ≠ none)
    {n : Nat} (p : ShapeRole B.Kind → Bool) (a : AC.ACState n) (s : Slot) :
    (B.installVote p a).mayVote s = p (B.voteRole s) := by
  cases hp : B.participationKind with
  | none => exact False.elim (h hp)
  | some k => simp only [VoteBinding.installVote, hp]

variable (sp : ACParams)
  {binding : optParam VoteBinding stock}

/-- Embed a raw digest among node roots, reserving `g` exclusively for genesis. -/
def taggedRoot (g h : Nat) : Nat := NodeAsChainShape.taggedRoot g h

/-- Inverse of `taggedRoot` on non-genesis roots. -/
def rawRoot (g r : Nat) : Nat := NodeAsChainShape.rawRoot g r

/-- The header's parent reference: genesis is `.root`, other node roots decode
to raw engine digests. -/
def parentRef (g : Nat) : Option Nat → ParentRef := NodeAsChainShape.parentRef g

/-- The block parent (by root) a header's parent reference names, with genesis root `g`. -/
def parentRoot (g : Nat) : ParentRef → Option Nat := NodeAsChainShape.parentRoot g

/-- The digest of header `h` among the digests `hs` the engine passed. -/
def rootOf (hs : List (Header Info × Nat)) (h : Header Info) : Option Nat :=
  NodeAsChainShape.rootOf hs h

/-! ## The shape -/

/-- The public parameters of `sp`: the type index of `goldilocksShape`. Only `n` (keys and
objects) and `ΔAC` (`skeleton`'s grid, overridden by `goldilocksShape`) are read from it. -/
abbrev _root_.Consensus.Goldilocks.AC.ACParams.pub : Public :=
  ⟨sp.n, sp.Δ, sp.toParams.hΔ⟩

/-- The block of a header `h` with digest `d`, signed by `k`, with the decoded payloads. -/
def blockOf (d : Nat) (h : Header Info) (k : Fin sp.n) (atts : List (FG.Att sp.n))
    (p : Payload sp.n) : Blk sp :=
  NodeAsChainShape.blockOf (P := sp.toParams) d h k atts p

/-- The skeleton uses protocol delay `Δ_p = pub.ΔAC`, selecting one proposer per `4Δ_p`, with
everyone in the poll role and no scheduled committee duties (`kinds` is empty; the binding supplies
its historical vote kind, that kind's selection and the participation kind); two poll steps (the
release of the bodies queued since the last tick), the node's tick as the poll proposal step, the
slot proposal, then two poll steps (the FG update and the release of the tick's bodies); one poll
step at every delivery (the release of the vote the delivery emitted, if any; the FG update is
never due at a delivery). -/
def skeleton (pub : Public) (binding : VoteBinding := stock) : Skeleton pub.n where
  grid := ⟨4 * pub.ΔAC, mul_pos (by decide) pub.ΔAC_pos⟩
  proposerSel := fun _ => .sized 1
  pollSel := .fixed Finset.univ
  Kind := binding.Kind
  decKind := binding.decKind
  kinds := []
  phase := fun _ => 0
  kindSel := binding.kindSel pub
  participationKind := binding.participationKind
  order := [.poll, .poll, .pollPropose, .propose, .poll, .poll]
  deliverOrder := [.poll]

variable {sp}

variable (sp) in
open Classical in
/-- The block a received object is the canonical object of, given the digests `hs` the engine
passed: a header signed in its slot's proposer role, whose indices decode, with a raw digest,
carrying its payload's objects, with well-formed attestations and a
valid AC payload. Such an object is `blockObj` of the block it decodes to. -/
noncomputable def decodeBlock
    (hs : List (Header Info × Nat)) :
    Wire sp.n (binding := binding) → Option (Blk sp) :=
  NodeAsChainShape.decodeBlock (P := sp.toParams) (decodeInfo sp.n)
    (payloadObjs (binding := binding)) AC.validPayload hs

variable (sp) in
/-- The node's top-level event a received object stands for, given the digests `hs`: the block,
vote or attestation it is the canonical object of; none for anything else (dropped). -/
noncomputable def canonEvent
    (hs : List (Header Info × Nat)) (o : Wire sp.n (binding := binding)) :
    Option (Node.Event (goldilocksNode sp)) :=
  NodeAsChainShape.canonEvent (wireCodec sp binding) hs o

open Classical in
/-- Processing one received object through its canonical node handler. A block the call newly
accepts (not held before the call, held after it) uses unsigned relay; `process` relays the
attestations that are new to the node (`newAttestations`). A refused receipt, including a block
already held, is not relayed (composition.tex §"Model"). Fresh vote insertions use the signed
queue in `apply`. Noncanonical wrappers make no call; their carried objects are processed
separately. -/
noncomputable def processOne (hs : List (Header Info × Nat))
    (st : State sp (binding := binding)) (o : Wire sp.n (binding := binding)) :
    State sp (binding := binding) :=
  NodeAsChainShape.processOne (wireCodec sp binding) (nodeAdapter sp binding) hs st o

/-- A block-shaped object: one that says a header item, as a block's canonical object does
(`blockObj`). Every other object is a vote, an attestation or a wrapper body. -/
def BlockShaped : Wire sp.n (binding := binding) → Prop := NodeAsChainShape.BlockShaped

/-- Processing `o` at `st` refuses a block: `o` is block-shaped and either fails the wire checks
(it is no canonical block: `decodeBlock` rejects its signature role, slot, indices, carried
objects, attestations or AC payload), or is a canonical block that `on_block` drops as of a
future slot or that the FG refuses (composition.tex §"Blocks"). -/
def Refuses (hs : List (Header Info × Nat))
    (st : State sp (binding := binding)) (o : Wire sp.n (binding := binding)) : Prop :=
  NodeAsChainShape.Refuses (wireCodec sp binding) (nodeAdapter sp binding) hs st o

/-- The objects a delivery of `o` at `st` processes, in preorder, with the state after them: `o`,
then, unless processing `o` refuses a block (`Refuses`), recursively every object it carries, each
from the state its predecessors leave. No handler runs for what a refused block carries, nor for
what a block-shaped object that fails the wire checks carries (composition.tex §"Blocks": the
check drops it with no effect); a later delivery can carry those objects again. Wrappers make no
node call, and their carried objects are processed. A canonical block is
processed before its payload votes and attestations, which receive their own message/attestation
calls when the block is accepted. Thus admitting a payload vote is followed by actual message
processing at the same delivery time, rather than merely adding it to the AC pool. -/
noncomputable def visit (hs : List (Header Info × Nat)) :
    State sp (binding := binding) → Wire sp.n (binding := binding) →
      List (Wire sp.n (binding := binding)) × State sp (binding := binding) :=
  NodeAsChainShape.visit (wireCodec sp binding) (nodeAdapter sp binding) hs

/-- `visit` of a list of carried objects, one after the other. -/
noncomputable def visitList (hs : List (Header Info × Nat)) :
    State sp (binding := binding) → List (Wire sp.n (binding := binding)) →
      List (Wire sp.n (binding := binding)) × State sp (binding := binding) :=
  NodeAsChainShape.visitList (wireCodec sp binding) (nodeAdapter sp binding) hs

/-- The objects a delivery of `o` at `st` processes (`visit`). -/
noncomputable def delivered (hs : List (Header Info × Nat))
    (st : State sp (binding := binding)) (o : Wire sp.n (binding := binding)) :
    List (Wire sp.n (binding := binding)) :=
  NodeAsChainShape.delivered (wireCodec sp binding) (nodeAdapter sp binding) hs st o

/-- What `process` relays of the attestations among the processed objects `os`: those not in the
pool `before` the delivery, one copy of each. -/
noncomputable def newAttestations (hs : List (Header Info × Nat)) (before : List (FG.Att sp.n))
    (os : List (Wire sp.n (binding := binding))) : List (Wire sp.n (binding := binding)) :=
  NodeAsChainShape.newAttestations (wireCodec sp binding) hs before os

variable (sp) in
/-- The Goldilocks engine operations at fixed protocol parameters and voting roles. -/
noncomputable def nodeOps (binding : VoteBinding)
    (sign : Fin sp.n → Time → Bool := fun _ _ => true)
    (release : Fin sp.n → Time → Bool := fun _ _ => true) :
    NodeAsChainShape.Ops sp.n binding.Kind Info Body Out (State sp binding) where
  init := initState sp binding
  clock st t := { st with now := t, ticked := false }
  propose := propose
  pollPropose st _ := ({ nodeTick st sign with ticked := true }, none)
  poll st t := poll st t release
  pollBatch st t := pollBatch st t release
  gossip st _ :=
    match st.relayBuf with
    | [] => []
    | cs => [(.data .relay, cs)]
  process := process
  recordOwn := recordOwn
  restore := restore
  out g st := outOf st.node st.now g

variable (sp) in
/-- The Goldilocks node as a chain shape over already chosen protocol parameters.
Its grid uses `sp.Δ` directly: only `Setup.params` converts the engine delay to protocol delay. -/
noncomputable def goldilocksShape (binding : VoteBinding := stock) :
    ChainShape sp.pub Out Info :=
  NodeAsChainShape.shape { skeleton sp.pub (binding := binding) with
    grid := ⟨4 * sp.Δ, mul_pos (by decide) sp.toParams.hΔ⟩ }
    (nodeOps sp binding) (binding.candidateRole sp.n)
    (conflicts (binding := binding))
    (isFGAtt (binding := binding))

/-! ## The family -/

/-- The Goldilocks family: `goldilocksShape` at `S.params pub hn` for every `hn`, through
`PubState`; the steps that output something (a proposal, a poll body, the gossip, the
output chains) output it at some proof of `1 ≤ n` and nothing without one. -/
noncomputable def goldilocks (S : Setup) :
    ChainShapeFamily schema Info := fun pub =>
  let binding := S.vote
  NodeAsChainShape.shape (skeleton pub (binding := binding))
    (NodeAsChainShape.familyOps fun hn =>
      nodeOps (S.params pub hn) binding (S.sign pub) (S.release pub))
    (binding.candidateRole pub.n)
    (conflicts (binding := binding)) (isFGAtt (binding := binding))

/-! ## Equations for the Goldilocks wire and state -/

/-- The family uses the Goldilocks duty grid and the setup's voting roles. -/
theorem goldilocks_skel_eq (S : Setup) (pub : Public) :
    (goldilocks S pub).skel = skeleton pub S.vote := by rfl

/-- Run the node proposal when there is a key; otherwise emit no proposal. -/
theorem goldilocks_propose_eq (S : Setup) (pub : Public) (st : PubState S pub) (s : Slot) :
    (goldilocks S pub).propose st s =
      if hn : 1 ≤ pub.n then (fun _ => (propose (st hn) s).1, (propose (st hn) s).2)
      else (st, none) := by rfl

/-- The proposal poll runs the node tick and marks the tick step done, but emits no proposal
directly. -/
theorem goldilocks_pollPropose_eq (S : Setup) (pub : Public) (st : PubState S pub) (t : Time) :
    (goldilocks S pub).pollPropose st t =
      if hn : 1 ≤ pub.n then (fun _ => { nodeTick (st hn) (S.sign pub) with ticked := true }, none)
      else (st, none) := by rfl

/-- The batch poll runs the Goldilocks poll, or emits nothing with no keys. -/
theorem goldilocks_pollBatch_eq (S : Setup) (pub : Public) (st : PubState S pub) (t : Time) :
    (goldilocks S pub).pollBatch st t =
      if hn : 1 ≤ pub.n then
        (fun _ => (pollBatch (st hn) t (S.release pub)).1, (pollBatch (st hn) t (S.release pub)).2)
      else (st, []) := by rfl

/-- Read the node's chain at its current time, or the empty chain with no keys. -/
theorem goldilocks_out_eq (S : Setup) (pub : Public) (st : PubState S pub) (g : Out) :
    (goldilocks S pub).out g st =
      if hn : 1 ≤ pub.n then outOf (st hn).node (st hn).now g else [] := by rfl

/-- Gossip wraps a nonempty relay queue once and otherwise emits nothing. -/
theorem goldilocks_gossip_eq (S : Setup) (pub : Public) (st : PubState S pub) (t : Time) :
    (goldilocks S pub).gossip st t =
      if hn : 1 ≤ pub.n then
        match (st hn).relayBuf with
        | [] => []
        | cs => [(.data .relay, cs)]
      else [] := by
  by_cases hn : 1 ≤ pub.n
  · unfold goldilocks NodeAsChainShape.shape NodeAsChainShape.familyOps
    simp only [dite_eq_left hn]
    unfold nodeOps
    cases h : (st hn).relayBuf <;> simp only [h] <;> rfl
  · unfold goldilocks NodeAsChainShape.shape NodeAsChainShape.familyOps
    simp only [dite_eq_right hn]

/-- Embedding a digest skips the reserved genesis root. -/
theorem taggedRoot_eq (g h : Nat) : taggedRoot g h = (if h < g then h else h + 1) := by rfl

/-- Recover a raw digest by undoing the gap at the genesis root. -/
theorem rawRoot_eq (g r : Nat) : rawRoot g r = (if r < g then r else r - 1) := by rfl

/-- A missing or genesis parent is `.root`; any other parent is a raw digest. -/
theorem parentRef_eq (g : Nat) (r : Option Nat) : parentRef g r = (match r with
  | none => .root
  | some r => if r = g then .root else .digest (rawRoot g r)) := by cases r <;> rfl

/-- Decode a parent reference as genesis or a tagged digest. -/
theorem parentRoot_eq (g : Nat) (p : ParentRef) : parentRoot g p = (match p with
  | .root => some g
  | .digest r => some (taggedRoot g r)) := by cases p <;> rfl

/-- Read the digest paired with the first matching header. -/
theorem rootOf_eq (hs : List (Header Info × Nat)) (h : Header Info) :
    rootOf hs h = (hs.find? fun q => q.1 == h).map (·.2) := by rfl

/-- A block header contains its parent reference, slot, input and encoded payloads. -/
theorem headerOf_eq (B : Blk sp) : headerOf sp B =
    ⟨parentRef sp.genesisRoot B.parent, B.slot, B.input, encodeInfo B.fgPayload B.acPayload⟩ := by
  rfl

/-- Reconstruct a block from its header, digest, signer and decoded payloads. -/
theorem blockOf_eq (d : Nat) (h : Header Info) (k : Fin sp.n) (atts : List (FG.Att sp.n))
    (p : Payload sp.n) : blockOf sp d h k atts p =
    ⟨taggedRoot sp.genesisRoot d, parentRoot sp.genesisRoot h.parent,
      h.pos, k, h.input, atts, p⟩ := by
  rfl

/-- A block object is a proposer-signed header carrying both payloads' objects. -/
theorem blockObj_eq (B : Blk sp) : blockObj sp (binding := binding) B =
    .mk (.signed B.proposer (.proposer B.slot)) (.item (headerOf sp B))
      (payloadObjs (binding := binding) B.fgPayload B.acPayload) := by rfl

open Classical in
/-- Decode a block only if its signature role, carried objects and payload checks agree. -/
theorem decodeBlock_eq (hs : List (Header Info × Nat)) (o : Wire sp.n binding) :
    decodeBlock sp hs o = (match o with
    | .mk (.signed k (.proposer s)) (.item h) cs =>
      match decodeInfo sp.n h.info, rootOf hs h with
      | some (atts, p), some d =>
        let B := blockOf sp d h k atts p
        if h.pos = s ∧ cs = payloadObjs (binding := binding) atts p ∧
            (∀ a ∈ atts, a.WellFormed) ∧ AC.validPayload B then some B else none
      | _, _ => none
    | _ => none) := by
  obtain ⟨a, m, cs⟩ := o
  cases a with
  | none => cases m <;> rfl
  | signed k r =>
    cases r <;> cases m <;> try rfl
    rename_i h
    have hr : NodeAsChainShape.rootOf hs h = rootOf hs h := rfl
    simp only [decodeBlock, NodeAsChainShape.decodeBlock, hr]
    cases decodeInfo sp.n h.info with
    | none => rfl
    | some ap =>
      rcases ap with ⟨atts, p⟩
      cases rootOf hs h with
      | none => rfl
      | some d =>
        have hb : NodeAsChainShape.blockOf (P := sp.toParams) d h k atts p =
            blockOf sp d h k atts p := rfl
        simp only [hb]

/-- Classify a receipt by trying the block, vote and attestation decoders in order. -/
theorem canonEvent_eq (hs : List (Header Info × Nat))
    (o : Wire sp.n binding) :
    canonEvent sp hs o =
      (match decodeBlock sp hs o, decodeVoteObj sp o, decodeAttObj sp o with
    | some B, _, _ => some (.block B)
    | none, some v, _ => some (.message v)
    | none, none, some a => some (.attestation a)
    | none, none, none => none) := by
  unfold canonEvent NodeAsChainShape.canonEvent
  have hb : NodeAsChainShape.decodeBlock (wireCodec sp binding).decode
      (wireCodec sp binding).carried
      (goldilocksNode sp).validPayload hs o = decodeBlock sp hs o := rfl
  have hv : (wireCodec sp binding).message o = decodeVoteObj sp o := rfl
  have ha : (wireCodec sp binding).attestation o = decodeAttObj sp o := rfl
  rw [hb, hv, ha]
  cases decodeBlock sp hs o <;> cases decodeVoteObj sp o <;> cases decodeAttObj sp o <;> rfl

open Classical in
/-- Dispatch a decoded receipt, relaying newly accepted blocks. -/
theorem processOne_eq (hs : List (Header Info × Nat))
    (st : State sp binding) (o : Wire sp.n binding) :
    processOne hs st o = (match canonEvent sp hs o with
    | some (.block B) =>
      let r := Node.onBlock st.self st.node st.now B
      relayIf (apply st none r)
        (st.node.fg.blocks B.root ≠ some B ∧ r.1.fg.blocks B.root = some B) o
    | some (.message v) => apply st (some o) (Node.onMessage st.self st.node st.now v)
    | some (.attestation a) => apply st none (Node.onAttestation st.node a)
    | _ => st) := by
  unfold processOne NodeAsChainShape.processOne
  have h : NodeAsChainShape.canonEvent (wireCodec sp binding) hs o =
      canonEvent sp hs o := rfl
  rw [h]
  cases canonEvent sp hs o with
  | none => rfl
  | some e => cases e <;> rfl

/-- Refuse block-shaped receipts unless they decode to a timely, FG-accepted block. -/
theorem refuses_iff (hs : List (Header Info × Nat))
    (st : State sp binding) (o : Wire sp.n binding) :
    Refuses hs st o ↔ BlockShaped o ∧ ∀ B, canonEvent sp hs o = some (.block B) →
      sp.toParams.slotOf st.now < B.slot ∨ st.node.fg.onBlock B = none := by rfl

open Classical in
/-- Visit the receipt first; descend into its carried objects only if it is not refused. -/
theorem visit_eq (hs : List (Header Info × Nat))
    (st : State sp binding)
    (a : Model.Auth sp.n (ShapeRole binding.Kind)) (m : Msg (Header Info) Body)
    (cs : List (Wire sp.n binding)) :
    visit hs st (.mk a m cs) =
      if Refuses hs st (.mk a m cs) then ([.mk a m cs], processOne hs st (.mk a m cs))
      else
        let r := visitList hs (processOne hs st (.mk a m cs)) cs
        (.mk a m cs :: r.1, r.2) := by
  rw [visit, NodeAsChainShape.visit]
  rfl

/-- An empty carried list leaves the state unchanged. -/
theorem visitList_nil_eq (hs : List (Header Info × Nat))
    (st : State sp binding) :
    visitList hs st [] = ([], st) := by rw [visitList, NodeAsChainShape.visitList]

/-- Visit the first carried object before the rest, threading the state and receipt order. -/
theorem visitList_cons_eq (hs : List (Header Info × Nat))
    (st : State sp binding) (o : Wire sp.n binding) (os : List (Wire sp.n binding)) :
    visitList hs st (o :: os) =
      (let r := visit hs st o; let r' := visitList hs r.2 os; (r.1 ++ r'.1, r'.2)) := by
  rw [visitList, NodeAsChainShape.visitList]
  rfl

/-- Delivery records the ordered objects returned by the receipt walk. -/
theorem delivered_eq (hs : List (Header Info × Nat))
    (st : State sp binding) (o : Wire sp.n binding) :
    delivered hs st o = (visit hs st o).1 := by rfl

/-- Process the delivered objects in order, starting from the original state, then queue the new
attestations for relay. -/
theorem process_eq (st : State sp binding) (o : Wire sp.n binding)
    (hs : List (Header Info × Nat)) :
    process st o hs =
      { (delivered hs st o).foldl (processOne hs) st with
        relayBuf := ((delivered hs st o).foldl (processOne hs) st).relayBuf ++
          newAttestations hs st.node.fg.atts (delivered hs st o) } := by
  have key : ∀ (os : List (Wire sp.n binding)) (st : State sp binding),
      os.foldl (fun st o => relayIf st True o) st = { st with relayBuf := st.relayBuf ++ os } := by
    intro os
    induction os with
    | nil => intro st; simp
    | cons o os ih => intro st; rw [List.foldl_cons, ih]; simp [relayIf]
  exact key _ _

/-- What is relayed as new is a processed object, and it is an attestation that the pool did not
hold before the delivery. -/
theorem mem_newAttestations {hs : List (Header Info × Nat)} {before : List (FG.Att sp.n)}
    {os : List (Wire sp.n binding)} {o : Wire sp.n binding} :
    o ∈ newAttestations hs before os ↔
      o ∈ os ∧ ∃ a, canonEvent sp hs o = some (.attestation a) ∧ a ∉ before := by
  exact List.mem_filter.trans (and_congr (@List.mem_dedup _ (_) _ _) (@decide_eq_true_iff _ (_)))

/-- Each new attestation is relayed once. -/
theorem nodup_newAttestations (hs : List (Header Info × Nat)) (before : List (FG.Att sp.n))
    (os : List (Wire sp.n binding)) : (newAttestations hs before os).Nodup := by
  exact (@List.nodup_dedup _ (_) _).filter _

/-- On own release, clear the relay queue or insert the block with its released digest. -/
theorem recordOwn_eq (st : State sp binding) (o : Wire sp.n binding)
    (hs : List (Header Info × Nat)) :
    recordOwn st o hs = (match o with
    | .mk .none (.data .relay) _ => { st with relayBuf := [] }
    | .mk (.signed k (.proposer _)) (.item h) _ =>
      match decodeInfo sp.n h.info, rootOf hs h with
      | some (atts, p), some d =>
        apply st none (Node.onBlock st.self st.node st.now (blockOf sp d h k atts p))
      | _, _ => st
    | _ => st) := by
  obtain ⟨a, m, cs⟩ := o
  cases a with
  | none => cases m with
    | item => rfl
    | data m => cases m <;> rfl
  | signed k r =>
    cases r <;> cases m <;> try rfl
    rename_i h
    have hr : NodeAsChainShape.rootOf hs h = rootOf hs h := rfl
    simp only [recordOwn, NodeAsChainShape.recordBlock, wireCodec, hr]
    cases decodeInfo sp.n h.info with
    | none => rfl
    | some ap => rcases ap with ⟨a, p⟩; cases rootOf hs h <;> rfl

open Classical in
/-- At a public time, queue AC tick emissions and set the FG duty from the calendar. -/
theorem nodeTick_eq (st : State sp binding)
    (sign : Fin sp.n → Time → Bool := fun _ _ => true) : nodeTick st sign =
    if sp.toParams.IsPublic st.now then
      let r := Node.acCall st.self st.node st.now .tick
      { apply st none (r.1, [r.2]) with fgDue := sign st.self st.now }
    else st := by rfl

/-- A proposal updates node state and, if present, encodes the head and payloads. -/
theorem propose_eq (st : State sp binding) (s : Slot) : propose st s =
    (let r := Node.acProposal st.node st.now
     let st' := { st with node := r.1 }
     match r.2.2 with
     | none => (st', none)
     | some (d, p) =>
       let atts := r.1.fg.proposalAttestations d.head
       (st', some (parentRef sp.genesisRoot (some d.head.root), encodeInfo atts p,
         payloadObjs atts p))) := by
  unfold propose NodeAsChainShape.propose
  cases h : (Node.acProposal st.node st.now).2.2 with
  | none => simp only [nodeAdapter, h]
  | some dp => rcases dp with ⟨d, p⟩; simp only [nodeAdapter, wireCodec, h]; rfl

/-- Clear the FG duty flag; if AC supplies an attestable source, queue the attestation when the
release schedule allows it at the node's time, processed by the own `on_attestation`, and hold
it otherwise, with only the record changed. -/
theorem fgUpdate_eq (st : State sp binding)
    (release : Fin sp.n → Time → Bool := fun _ _ => true) : fgUpdate st release =
    (let r := Node.acToFG st.node st.now
     let st₁ := { st with node := r.1, fgDue := false }
     match r.2.2 with
     | none => st₁
     | some C => match r.1.fg.attest r.1.record st.self C with
       | none => st₁
       | some (a, Λ') =>
         if release st.self st.now then
           { st₁ with
             node := (Node.onAttestation { r.1 with record := Λ' } a).1
             outbox := st₁.outbox ++ [.att (encodeAtt a)] }
         else
           { st₁ with
             node := { r.1 with record := Λ' }
             held := st₁.held ++ [a] }) := by
  unfold fgUpdate NodeAsChainShape.fgUpdate
  cases h : (Node.acToFG st.node st.now).2.2 with
  | none => simp only [nodeAdapter, h]
  | some B =>
    simp only [nodeAdapter, h]
    cases (Node.acToFG st.node st.now).1.fg.attest
      (Node.acToFG st.node st.now).1.record st.self B with
    | none => rfl
    | some ar => rcases ar with ⟨a, r⟩; rfl

/-- With no remaining fuel the parent walk returns no headers. -/
theorem chainTo_zero_eq (blocks : Nat → Option (Blk sp)) (B : Blk sp) :
    chainTo blocks 0 B = [] := by rfl

/-- Walk a non-genesis parent's chain before appending the current header. -/
theorem chainTo_succ_eq (blocks : Nat → Option (Blk sp)) (fuel : Nat) (B : Blk sp) :
    chainTo blocks (fuel + 1) B = (if B.root = sp.genesisRoot then [] else
      (match B.parent.bind blocks with | some Bp => chainTo blocks fuel Bp | none => []) ++
        [headerOf sp B]) := by
  rw [chainTo, NodeAsChainShape.chainTo]
  split_ifs
  · rfl
  · cases B.parent.bind blocks <;> rfl

/-- Restart through the node handler, installing the key and time and clearing the FG duty flag. -/
theorem restore_eq (k : Fin sp.n) (d : State sp binding) (t : Time) : restore k d t =
    (let r := Node.restart k d.node t
     { apply { d with self := k, now := t } none r with fgDue := false }) := by rfl

end Consensus.Goldilocks.AsChainShape

end
