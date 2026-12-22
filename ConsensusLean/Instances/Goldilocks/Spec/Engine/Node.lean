module
public import ConsensusLean.Instances.Goldilocks.Spec.Engine.Adapter
public import ConsensusLean.Instances.Goldilocks.Spec.Engine.Wire
public import ConsensusLean.Instances.Goldilocks.Spec.Run.Goldilocks
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The Goldilocks node that the engine runs

The node of `Spec/Node` over `goldilocksAC`, with what the execution model needs around it: its
queues of messages to send, its reading of received objects, and its steps (`nodeOps`).
`goldilocksFamily` (`Family.lean`) puts these steps into a `Model.Protocol`. Decisions
(`docs/decisions.md` §"Goldilocks model choices"):

* **Digest.** The engine hashes the header; the node's digest is `dgOf hash g`
  (`dgOf`, `Lemmas/Simulation/TraceDefs`): `none ↦ g` (the genesis root is a parameter) and
  `some r ↦ taggedRoot g (hash header)`. The injective tag
  reserves `g` for genesis; `parentRef` decodes other node roots to raw engine digests.
  In particular, `.digest g` names a non-genesis block, not a second genesis representation.
  Every admitted block satisfies `RootOk` without the node evaluating the hash.
* **Steps.** A tick runs two polls, the node's tick step (the poll proposal duty), the slot
  proposal if a positive slot starts at this time, and two more polls. A delivery is followed by
  one poll.
* **Clock.** `clock` opens every tick: it sets the time and marks the tick step as not yet run
  (`ticked`), and the protocol stores the transactions received so far. In a valid run only an
  awake node ticks, so a sleeping node's state does not change.
* **The tick step** never proposes. At a public time it calls the node's tick (`ac_on_tick`),
  queues the votes that this emits, and marks the FG update as due if the signing calendar allows.
* **The slot proposal** is C0.4's proposal step (`ac_proposal`, then the own `on_block` through
  `recordOwn`, which brings the digest). The engine releases a block only if the node has seen
  everything the block carries.
* **A poll** first runs the FG update if it is due, then releases the oldest body of the outbox, a
  queue of emitted votes and signed attestations served in order. So a body leaves at the first
  poll that finds it at the head, which need not be in the event that queued it. The two polls
  that open a tick serve what earlier events left in the queue. The FG update is due only between
  a tick step and the next poll, so the poll at a delivery never runs it.
* **The FG update** is `ac_to_fg`, then `attest` (written out as `Node.tickStep … .fgUpdate`
  does). The record changes at the signing. If the release schedule allows release at that time,
  the own `on_attestation` runs at once and the attestation joins the outbox. Otherwise it is held
  (`held`): not in the node's pool, so no proposal carries it.
* **Held attestations.** The first poll after the tick step of its time (`ticked`) at which the
  schedule allows release processes every held attestation, oldest first, before that poll's FG
  update, and releases them at the end of its batch, after the batch's other candidates. The pool
  is in admission order, which can differ from signing order and from release order. Votes never
  wait for held attestations.
* **Relay.** A newly accepted block or an attestation is relayed at the gossip of its event as
  a carried object of an unsigned `.relay` wrapper; a delivery's emission and relay leave at the
  delivery's own time (`Model.Run.deliver`), as the spec's relay rule sends them.
  Fresh vote insertions instead queue `.voteForward` envelopes, signed by the admitting node
  and stamped with its admission time. The envelope carries the canonical vote, which recursive
  delivery visits again. Restart stamping does not create vote envelopes.
  Separately, successful block acceptance cuts queue fresh signed `.forward` wrappers, including
  own proposals. The durable node-root map supplies exact same-origin parent wrappers. A selected
  `pollBatch` emits its ordinary body, block wrappers in acceptance order, then vote envelopes;
  `releaseAll` checks each against actual prefix holdings. Duplicate/refused calls neither mint
  wrappers nor relay the block. Unsigned compatibility relay is retained, but certifies no
  acceptance timestamp.
* **Restart.** `restore` takes the whole pre-restart node state and applies `ac_restart`: as in
  the spec (composition.tex §"State"), `Σ` and `Λ` are kept and `𝒜` is replaced by
  `ac_restart(𝒜, Φ, t)`, which keeps only the locks, the latest confirmation and the permission to
  vote (`mayVote`), and emits nothing. The outbox, the relay and forwarding queues and the held
  attestations are kept too, and later polls and gossip serve them. No FG update is due.
* **Outputs.** `confirmed` is `ac_confirmed`, `finalized` is `Σ.F`, each as the chain of
  headers from genesis (excluded) to the block, read from `Σ.T` by parent walk (fuel: the slot).
* **Parameters.** `ΔAC` and `n` come from the public parameters and the rest from a `Setup`.
  `Params` needs `1 ≤ n`; the protocol keeps that dependence out of its types (`PubState`), so that
  a run's state is a Goldilocks state at any proof of `1 ≤ n`. -/

namespace Consensus.Goldilocks.AsChainShape

open Blocks Shape
open AC (ACParams goldilocksAC Vote Payload)
open Consensus.Model (Public)

variable (sp : ACParams)
  {binding : optParam VoteBinding stock}

/-- A node block of the Goldilocks node. -/
abbrev Blk := NodeBlock sp.toParams (Payload sp.n)

/-- The header of a non-genesis block (its root is the digest of this header). -/
def headerOf (B : Blk sp) : Header Info :=
  NodeAsChainShape.headerOf (P := sp.toParams) encodeInfo B

/-- The shape's state: the own key, the node state `(Σ, 𝒜, Λ)`, the current time (set by the
clock), the bodies emitted or signed and not yet released, the admitted objects not yet relayed,
and whether the FG update of the current tick is due. -/
structure State (binding : VoteBinding := stock) where
  /-- The own validator index. -/
  self : Fin sp.n
  /-- The node state. -/
  node : NodeState (goldilocksNode sp)
  /-- The time of the last tick (or restart). -/
  now : Time
  /-- Bodies to sign and release, oldest first. -/
  outbox : List Body
  /-- Admitted objects to relay at the next gossip. -/
  relayBuf : List (Wire sp.n (binding := binding))
  /-- The FG update of this tick has not run yet. -/
  fgDue : Bool
  /-- Exact locally created wrappers, indexed by node root and retained across restarts. -/
  wrappers : Nat → Option (Wire sp.n (binding := binding)) := fun _ => none
  /-- Signed forwarding bodies awaiting the next selected poll, in acceptance order. -/
  forwards : List (Time × List (Wire sp.n (binding := binding))) := []
  /-- Fresh vote admissions awaiting signed poll publication, retained across restarts: the
  admission time, the vote and its exact signed object (as received, or the own one). -/
  voteForwards : List (Time × Vote sp.n × Wire sp.n (binding := binding)) := []
  /-- The node's vote authentication, installed at `init`, retained across restarts. -/
  voteIO : VoteAuth sp.n binding := ⟨fun _ _ _ _ => false, fun _ _ => none⟩
  /-- Own signed attestations not yet released, oldest first: the release schedule refused
  release at their signing time and at every poll since. Retained across restarts. -/
  held : List (FG.Att sp.n) := []
  /-- The tick step of the current time has run (set by the poll proposal step, cleared by the
  clock): held attestations are released and processed only after it. -/
  ticked : Bool := false

variable {sp}

/-- The own proof for an own vote, in the vote's role. -/
def ownToken (io : VoteAuth sp.n binding) (v : Vote sp.n) : Option Nat :=
  io.own (binding.voteRole v.slot) (encodeVote v)

/-- The votes the cuts emit, as bodies to release, each with its own proof; a vote without
a proof is not released. -/
def emitted (io : VoteAuth sp.n binding) (cs : List (Cut (goldilocksNode sp))) : List Body :=
  cs.flatMap fun
    | .ac ℓ => ℓ.emits.filterMap fun e =>
        (ownToken (binding := binding) io e.msg).map fun z => .vote (encodeVote e.msg) z
    | .fg _ => []

/-- Queue `o` for relay if `c`. -/
def relayIf (st : State sp (binding := binding))
    (c : Prop) [Decidable c] (o : Wire sp.n (binding := binding)) :
    State sp (binding := binding) :=
  if c then { st with relayBuf := st.relayBuf ++ [o] } else st

variable (sp) in
/-- The canonical object of a non-genesis block: its header as an item signed by its proposer in
its slot's proposer role, carrying its payload's objects. -/
def blockObj (B : Blk sp) : Wire sp.n (binding := binding) :=
  NodeAsChainShape.blockObj (P := sp.toParams) encodeInfo (payloadObjs (binding := binding)) B

variable (sp) in
/-- A signed forwarding wrapper. The optional exact parent wrapper precedes the canonical
child block, so recursive delivery processing replays the parent first. Construction alone
does not certify acceptance or freshness, or that the carried objects have been seen. -/
def forwardObj (origin : Fin sp.n) (acceptedAt : Time)
    (parent : Option (Wire sp.n (binding := binding)))
    (B : Blk sp) : Wire sp.n (binding := binding) :=
  .mk (.signed origin .poll) (.data (.forward acceptedAt))
    (parent.toList ++ [blockObj sp (binding := binding) B])

/-- Queue a wrapper only for an actual successful block cut. Parent lookup uses node roots;
the wire encoding stays in `blockObj`. A missing non-genesis parent leaves the queue unchanged:
the reachable-state invariant must rule out that case, rather than minting an orphan wrapper. -/
def queueAccepted (st : State sp (binding := binding))
    (B : Blk sp) : State sp (binding := binding) :=
  match B.parent with
  | none => st
  | some root =>
      let parent := if root = sp.genesisRoot then some none else (st.wrappers root).map some
      match parent with
      | none => st
      | some p =>
          { st with
            wrappers := Function.update st.wrappers B.root
              (some (forwardObj sp (binding := binding) st.self st.now p B))
            forwards := st.forwards ++
              [(st.now, p.toList ++ [blockObj sp (binding := binding) B])] }

/-- Record handler state and emissions, then queue successful acceptances and fresh vote
insertions. Candidate votes come from message calls and own emissions (a block call admits no
vote, and neither does restart stamping). The pool difference preserves admission's duplicate and
two-vote-cap checks. A fresh received vote is queued with the exact object it arrived in
(`origin`); a fresh own vote with its own signed object and the same proof as its release. -/
def apply (st : State sp (binding := binding))
    (origin : Option (Wire sp.n (binding := binding)))
    (r : NodeState (goldilocksNode sp) × List (Cut (goldilocksNode sp))) :
    State sp (binding := binding) :=
  let publications := r.2.foldl (fun s c => match c with
    | .fg (.block B true) => queueAccepted s B
    | _ => s) st
  let candidates := r.2.flatMap fun
    | .fg _ => []
    | .ac ℓ =>
        (match ℓ.call with
          | .message v => [v]
          | _ => []) ++ ℓ.emits.map (·.msg)
  let own := r.2.flatMap fun
    | .fg _ => []
    | .ac ℓ => ℓ.emits.map (·.msg)
  let objOf : Vote sp.n → Option (Wire sp.n (binding := binding)) := fun v =>
    if v ∈ own then (ownToken (binding := binding) st.voteIO v).map (voteObj (binding := binding) v)
    else origin
  let admitted := candidates.dedup.filter fun v =>
    v ∉ st.node.ac.pool v.slot ∧ v ∈ r.1.ac.pool v.slot
  { st with
    node := r.1
    outbox := st.outbox ++ emitted (binding := binding) st.voteIO r.2
    wrappers := publications.wrappers
    forwards := publications.forwards
    voteForwards := st.voteForwards ++ admitted.filterMap fun v => (objOf v).map (st.now, v, ·) }

variable (sp) in
/-- The vote a received object is the canonical object of (`voteObj`), when the node's verifier
accepts its proof: the presented signed vote (`presented`), checked by `io.check`. A vote that
fails the check makes no message call. -/
def decodeVoteObj (io : VoteAuth sp.n binding) (o : Wire sp.n (binding := binding)) :
    Option (Vote sp.n) :=
  match presented (binding := binding) o with
  | some ((k, r, w), z) => if io.check k r w z = true then decodeVote sp.n w else none
  | none => none

variable (sp) in
/-- The well-formed attestation a received object is the canonical object of (`attObj`): signed
by its validator in the `.poll` role, carrying nothing. -/
def decodeAttObj :
    Wire sp.n (binding := binding) → Option (FG.Att sp.n)
  | .mk (.signed k .poll) (.data (.att w)) [] =>
      (decodeAtt sp.n w).filter fun a => k = a.val ∧ a.WellFormed
  | _ => none

/-- The Goldilocks header payload and carried objects, with vote and attestation decoding. -/
def wireCodec (sp : ACParams) (binding : VoteBinding)
    (io : VoteAuth sp.n binding) :
    NodeAsChainShape.WireCodec (goldilocksNode sp) binding.Kind Info Body where
  encode := encodeInfo
  decode := decodeInfo sp.n
  carried := payloadObjs (binding := binding)
  message := decodeVoteObj sp (binding := binding) io
  attestation := decodeAttObj sp (binding := binding)

/-- Connect node handlers to the Goldilocks clock, duty flag and publication queues. -/
noncomputable def nodeAdapter (sp : ACParams)
    (binding : VoteBinding)
    (sign : Fin sp.n → Time → Bool := fun _ _ => true)
    (release : Fin sp.n → Time → Bool := fun _ _ => true) :
    NodeAsChainShape.Adapter (goldilocksNode sp) binding.Kind Info Body
      (State sp binding) where
  self := State.self
  node := State.node
  now := State.now
  setNode st node := { st with node }
  setDue st fgDue := { st with fgDue }
  wake st self now := { st with self, now }
  applyCuts := apply
  relayIf := relayIf
  attest st node a :=
    if release st.self st.now then
      { st with node := (Node.onAttestation node a).1, outbox := st.outbox ++ [.att (encodeAtt a)] }
    else { st with node, held := st.held ++ [a] }
  sign := sign

/-- Processing a delivered object: its `delivered` objects one by one through `processOne`. -/
noncomputable def process
    (st : State sp (binding := binding))
    (o : Wire sp.n (binding := binding)) (hs : List (Header Info × Nat)) :
    State sp (binding := binding) :=
  NodeAsChainShape.process (wireCodec sp binding st.voteIO) (nodeAdapter sp binding) st o hs

/-- Recording an own released object: the relay wrapper empties the relay queue; the own block
(now with its digest) goes through the own `on_block`, as `propose_block` does; a released vote
or attestation was admitted when emitted or signed. -/
noncomputable def recordOwn
    (st : State sp (binding := binding))
    (o : Wire sp.n (binding := binding)) (hs : List (Header Info × Nat)) :
    State sp (binding := binding) :=
  match o with
  | .mk .none (.data .relay) _ => { st with relayBuf := [] }
  | .mk (.signed k (.proposer _)) (.item h) _ =>
      NodeAsChainShape.recordBlock (wireCodec sp binding st.voteIO) (nodeAdapter sp binding)
        st k h hs
  | _ => st

/-- The public tick queues `ac_on_tick` votes and sets the FG duty from the signing calendar. -/
noncomputable def nodeTick
    (st : State sp (binding := binding)) (sign : Fin sp.n → Time → Bool := fun _ _ => true) :
    State sp (binding := binding) :=
  NodeAsChainShape.nodeTick (nodeAdapter sp binding sign) st

/-- The slot proposal of the slot's proposer: `ac_proposal`; the header names the head and
carries the proposal's attestations (`proposal_attestations`) and the AC payload. The engine
writes the slot and the input and signs; the own `on_block` runs in `recordOwn`. -/
noncomputable def propose
    (st : State sp (binding := binding))
    (_s : Slot) : State sp (binding := binding) ×
      Option (ParentRef × Info × List (Wire sp.n (binding := binding))) :=
  NodeAsChainShape.propose (wireCodec sp binding st.voteIO) (nodeAdapter sp binding) st _s

/-- The FG update: `ac_to_fg`, then `attest(C)` at the source `C` it returns (`fg_attest`; when
it signs, the new record, the own `on_attestation` and the attestation queued), as
`Node.tickStep … .fgUpdate`. -/
noncomputable def fgUpdate
    (st : State sp (binding := binding))
    (release : Fin sp.n → Time → Bool := fun _ _ => true) :
    State sp (binding := binding) :=
  NodeAsChainShape.fgUpdate (nodeAdapter sp binding (release := release)) st

/-- A poll step: the FG update when due (its attestation queued or held by `release`), then the
oldest queued ordinary body.
Clear the forwarding queue; `pollBatch` captures its contents before this step. -/
noncomputable def poll
    (st : State sp (binding := binding))
    (_ : Time) (release : Fin sp.n → Time → Bool := fun _ _ => true) :
    State sp (binding := binding) ×
      Option (Body × List (Wire sp.n (binding := binding))) :=
  let st₁ := if st.fgDue then fgUpdate st release else st
  match st₁.outbox with
  | [] => ({ st₁ with forwards := [], voteForwards := [] }, none)
  | b :: rest => ({ st₁ with outbox := rest, forwards := [], voteForwards := [] }, some (b, []))

/-- Keep the ordinary emission and parent-first block wrappers at their original offsets,
then drain vote envelopes, then, after the tick step of the node's time and when the release
schedule allows it then, every held attestation, oldest first; these are processed by the
own `on_attestation`, in that order, before the poll's FG update. The queues are read before
polling; the FG update admits no votes. The engine signs the list and checks each candidate
against its actual release prefix. -/
noncomputable def pollBatch
    (st : State sp (binding := binding))
    (t : Time) (release : Fin sp.n → Time → Bool := fun _ _ => true) :
    State sp (binding := binding) ×
      List (Body × List (Wire sp.n (binding := binding))) :=
  let flush := release st.self st.now && st.ticked
  let r := poll (if flush then
      { st with held := [], node := st.held.foldl (fun n a => (Node.onAttestation n a).1) st.node }
    else st) t release
  (r.1, r.2.toList ++ (st.forwards.map fun p => (.forward p.1, p.2)) ++
    (st.voteForwards.map fun p => (.voteForward p.1 (encodeVote p.2.1), [p.2.2])) ++
    (if flush then st.held.map fun a => (.att (encodeAtt a), []) else []))

/-- The chain of headers from genesis (excluded) to `B`, oldest first, by parent walk in the
held blocks `blocks`, with `fuel` steps at most. -/
noncomputable def chainTo (blocks : Nat → Option (Blk sp)) : Nat → Blk sp → Chain Info :=
  NodeAsChainShape.chainTo (P := sp.toParams) (headerOf sp) blocks

/-- The output chains of a node state at time `t`: `finalized` is `Σ.F`, `confirmed` is
`ac_confirmed(𝒜, fg_to_ac(Σ), t)`; each as the chain of headers up to it (fuel: the slot, which
bounds the height). -/
noncomputable def outOf (st : NodeState (goldilocksNode sp)) (t : Time) : Out → Chain Info
  | .finalized => chainTo st.fg.blocks (st.fg.F.slot + 1) st.fg.F
  | .confirmed =>
    let C := (goldilocksNode sp).confirmed st.ac (Node.frame st) t
    chainTo st.fg.blocks (C.slot + 1) C

/-- A restart at time `t`: `𝒜` becomes `ac_restart(𝒜, Φ, t)` (only the locks, the latest
confirmation and `mayVote` persist, and it emits nothing), the time is set, no FG update is due.
`Σ`, `Λ`, the queued bodies, the relay queue and the forwarding state are kept. -/
noncomputable def restore (k : Fin sp.n)
    (d : State sp (binding := binding)) (t : Time) : State sp (binding := binding) :=
  NodeAsChainShape.restore (nodeAdapter sp binding) k d t

variable (sp) in
/-- The Goldilocks engine operations at fixed protocol parameters and voting roles. -/
noncomputable def nodeOps (binding : VoteBinding)
    (sign : Fin sp.n → Time → Bool := fun _ _ => true)
    (release : Fin sp.n → Time → Bool := fun _ _ => true) :
    NodeAsChainShape.Ops sp.n binding.Kind Info Body Out (State sp binding) where
  init k m := ⟨k, Node.initWith (goldilocksNode sp)
    (binding.installVote (fun r => (m.own r).isSome) (goldilocksNode sp).initial),
    0, [], [], false, fun _ => none, [], [], voteAuth m, [], false⟩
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

/-! ## The parameters -/

/-- The parameters of the Goldilocks node not fixed by the public parameters:
the genesis root, the FG timeout `δ_t`, the lock window `k`, the fast increment `c`, the
optimistic switch, the deep-source depth, the FG quorum rule, and vote binding at every
parameter set. -/
structure Setup where
  /-- The genesis root. -/
  genesisRoot : Nat
  /-- The FG timeout parameter `δ_t`. -/
  δt : Nat
  /-- The lock window `k ≥ 2`. -/
  k : Nat
  two_le_k : 2 ≤ k
  /-- The fast increment `c ≥ 2` (`ACParams.c`). -/
  c : Nat
  two_le_c : 2 ≤ c
  /-- Historical vote authentication, permission and threshold denominator. -/
  vote : VoteBinding
  /-- Whether a validator may run `ac_to_fg` and `fg_attest` at a public time.
  By default every public tick may sign. -/
  sign : (pub : Public) → Fin pub.n → Time → Bool := fun _ _ _ => true
  /-- Whether a validator may release its held signed FG attestations at a time.
  By default every time releases, so nothing is ever held. -/
  release : (pub : Public) → Fin pub.n → Time → Bool := fun _ _ _ => true
  /-- Whether the optimistic confirmation runs, one value for the whole protocol.
  By default it runs (the stock node). -/
  optimistic : Bool := true
  /-- The deep-source depth `D` in slots, one value for the whole protocol (`ACParams.deepDepth`).
  By default there are no deep sources (the stock node). -/
  deepDepth : Option Nat := none
  /-- The FG quorum rule at the FG parameters of the run (`n`, `δ_t` and the genesis root).
  By default it counts `⌈2n/3⌉` signers (the stock node). The certified statements assume this
  default. -/
  quorum : (gp : FG.FGParams) → FG.QuorumRule gp.n := fun gp => .stock gp.n gp.hn

/-- The AC parameters use protocol delay `pub.ΔAC` and slots of four protocol delays: L0 delivers
strictly before the bound (`CommLog.PSync`), which is the node's deadline `[τ, max(τ, w) + Δ)`.
The run's proposer selection is independent of these runtime parameters. -/
abbrev Setup.params (S : Setup) (pub : Public) (hn : 1 ≤ pub.n) : ACParams where
  toParams :=
    { n := pub.n
      hn := hn
      Δ := pub.ΔAC
      hΔ := pub.ΔAC_pos
      slotTime := fun s => 4 * pub.ΔAC * s
      slotTime_zero := by simp
      slotTime_strictMono := fun a b h =>
        mul_lt_mul_of_pos_left (by exact_mod_cast h) (by have := pub.ΔAC_pos; linarith)
      slotTime_public := fun s => ⟨4 * s, by ring⟩
      genesisRoot := S.genesisRoot
      δt := S.δt
      quorum := S.quorum { n := pub.n, hn := hn, δt := S.δt, genesis := S.genesisRoot } }
  slotTime_eq := fun _ => rfl
  k := S.k
  two_le_k := S.two_le_k
  c := S.c
  two_le_c := S.two_le_c
  committeeSize := S.vote.committeeSize pub
  optimistic := S.optimistic
  deepDepth := S.deepDepth

/-- The shape's state at the public parameters `pub`: a Goldilocks state at every proof that
`pub` has a validator. The dependence on `1 ≤ n` (which `Params` needs) is thus in the state's
*values*, never in the family's types: `(goldilocks S pub).State` is this function type, `.Body`
is `Body`, `.skel.Kind` is `S.vote.Kind`, and a run's state at `hn` is `st hn : State …` without a
cast. Without a validator there are no keys, no duties with an effect and no outputs. -/
def PubState (S : Setup) (pub : Public) : Type :=
  (hn : 1 ≤ pub.n) → State (S.params pub hn) (binding := S.vote)

end Consensus.Goldilocks.AsChainShape

end
