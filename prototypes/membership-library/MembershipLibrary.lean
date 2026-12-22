import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import ConsensusLean.Instances.Goldilocks.Family
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Spec.Model.Objects
import ConsensusLean.Spec.Model.Run
import ConsensusLean.Spec.Problem.Basic
import ConsensusLean.Spec.Problem.Network
import Lean
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fintype.Card
set_option linter.all false
set_option autoImplicit false
/-! ## Protocol -/
section


/-! # The protocol interface (L1)

What a protocol supplies to the execution model: its types, who may act in
each role (closed selection syntax), a state machine, its output ledgers (one
per output identifier of its schema), and its slashing rule. There is no slot,
proposer or block here: a proposer is a role whose selection has one key and
whose duty acts at the proposal time, and blocks are items of the protocol.

Honest code knows the public parameters `n`, `ΔAC` and `ΔFG`, its own key
(`init` and `restore` receive it) and its own role membership (`init` receives
it). It is not given other nodes' membership, except what `Membership.check` tells it. It never
sees the PKI, the fault profile, the GST, the awake profile, the submission or relay functions, or
the hash function: the engine gives it its own and relayed transactions (at its
ticks) and the digests of the items it receives or signs. Dispatch is engine-side:
a candidate is signed only if the key is selected for both the duty and candidate roles.
Hiding the selection
from honest code buys nothing against the all-knowing adversary, and
the model does not attempt it. -/

namespace Consensus.ModelB
open Model (Auth Msg Obj Event Public Key SelSpec pubOf)

/-- What a node can do about role membership. `own r` is `none` if the node is not selected for role
`r`; otherwise it gives a proof of membership for any body, whether or not the node signs it.
`check k r b z` says whether `z`, which can be any number, is the proof of selected key `k` for body
`b` in role `r`. A check says nothing about who signed `b`. The interface does not stop a protocol
from learning who is selected, by trying proofs. Goldilocks only checks proofs that a vote shows it,
and ePBS never checks one. -/
structure Membership (n : Nat) (Role Body : Type) where
  own : Role → Option (Body → Nat)
  check : Fin n → Role → Body → Nat → Bool

/-- A protocol for public parameters `pub`, with output identifiers `Out`. -/
structure Protocol (pub : Public) (Out : Type) : Type 1 where
  State : Type
  /-- Signing roles. A signature binds its role. -/
  Role : Type
  /-- Duties: each executes, at the times `duties` lists it, only when its role (`role`) selects
  the key; each candidate it returns is signed in that candidate's role (`candidateRole`). -/
  Duty : Type
  /-- Items: what the engine hashes (for example block headers). -/
  Item : Type
  /-- Protocol data. -/
  Body : Type
  /-- What a restart keeps. -/
  Durable : Type
  decRole : DecidableEq Role
  decItem : DecidableEq Item
  decBody : DecidableEq Body
  /-- Items are countable, so an injective hash exists. -/
  cntItem : Countable Item
  /-- The bodies for which the model leaves the signer's membership to the protocol: a valid run may
  deliver them signed by an unselected key, and nothing here makes the protocol check
  (`Membership.check`). For every other signed object, a valid run delivers only selected signers
  (`Run.Credentials`). -/
  checks : Body → Bool := fun _ => false
  /-- Who may act in each role: public, closed syntax; the run picks an
  admissible set of keys. -/
  selSpec : Role → SelSpec pub.n
  role : Duty → Role
  /-- The role authorizing a candidate, including a queued historical message.
  Both the duty role and this role must select the signing key. -/
  candidateRole : Duty → Msg Item Body → Role := fun d _ => role d
  /-- The signing population whose participation is observed at time `t`.
  `none` observes the whole population; `some r` observes the actual selection
  of role `r`. This public query cannot inspect state, faults or awake profiles. -/
  participationRole : Time → Option Role := fun _ => none
  /-- The duties due at a time, in the order the engine runs them (one after
  the other, each from the state the previous one left). -/
  duties : Time → List Duty
  /-- The duties the engine runs at a delivery at the given time, in order,
  after `process` and before gossip, so that what a receipt makes the node
  emit leaves at the delivery's own time. Default: none. -/
  deliverDuties : Time → List Duty := fun _ => []
  /-- The initial state, given the own key and what it can prove and check about role membership. -/
  init : Key pub → Membership pub.n Role Body → State
  /-- The clock update at a tick, with the node's cumulative own and relayed transactions
  so far. -/
  clock : State → Time → List Tx → State
  /-- Duty `d`: the new state and ordered candidates. A candidate `m` is signed in
  `candidateRole d m` (by default the duty's role `role d`), and only if both that role and the
  duty's role select the key; otherwise it is dropped. The duty's role gates execution: an
  unselected duty does not execute. For a selected duty the engine applies
  the state even if candidates are refused. Own membership is known at init;
  there is no release feedback, no fault or awake oracle, and no other nodes'
  membership. A later duty (also within the tick)
  learns of a successful release only through `recordOwn`. A purely local
  step returns `[]`. Candidates are released in list order through `releaseAll`;
  each successful release updates holdings before the next candidate's guards. -/
  act : State → Duty → State × List (Msg Item Body × List (Obj pub.n Role Item Body))
  /-- Unsigned objects (items allowed). Relay of received objects is done here,
  by carrying them. -/
  gossip : State → Time → List (Msg Item Body × List (Obj pub.n Role Item Body))
  /-- Processing a raw arrival, with the digests of the items it contains.
  Total: any object, at any time, whether or not the node has seen what it refers to.
  Buffering, retries and consensus admission belong to the protocol. -/
  process : State → Obj pub.n Role Item Body → List (Item × Nat) → State
  /-- Recording an object the node has just released, with the digests of the
  items it contains. -/
  recordOwn : State → Obj pub.n Role Item Body → List (Item × Nat) → State
  durable : State → Durable
  /-- The state after a restart of the node with the given key, from what it
  kept, at the restart time. -/
  restore : Key pub → Durable → Time → State
  /-- The output ledgers, one per output identifier. -/
  out : Out → State → Ledger
  /-- The slashing rule: two objects that, signed by one validator, convict
  it. -/
  conflicts : Obj pub.n Role Item Body → Obj pub.n Role Item Body → Bool
  /-- The FG attestation objects: delivered within the FG delay `ΔFG` instead of `ΔAC`
  (`CommLog.fgAtt`, through `Run.log`). Every other object is delivered within
  `ΔAC`. Default: none. -/
  isFGAtt : Obj pub.n Role Item Body → Prop := fun _ => False

attribute [instance] Protocol.decRole Protocol.decItem Protocol.decBody Protocol.cntItem

/-- `sel` is an admissible selection of `P`: admissible for every role. -/
def Protocol.SelAdmits {pub : Public} {Out : Type} (P : Protocol pub Out)
    (sel : P.Role → Finset (Fin pub.n)) : Prop :=
  ∀ r, (P.selSpec r).Admits (sel r)

/-- Wire objects of a protocol. -/
abbrev Protocol.Object {pub : Public} {Out : Type} (P : Protocol pub Out) : Type :=
  Obj pub.n P.Role P.Item P.Body

/-- A protocol for every choice of the public parameters, with the outputs of
schema `O`. -/
abbrev ProtocolFamily (O : OutputSchema) := (pub : Public) → Protocol pub O.Id

end Consensus.ModelB

end

/-! ## Run -/
section


/-! # Runs and the engine (L1)

A run fixes everything the protocol does not choose: the validators
compromised by each time (growing), the horizon, the scheduler's events, the
PKI (which validator owns each key), the selection (which keys act in each
role), the transactions submitted to every
node and those the network relays to it, and the hash function. The engine runs the protocol on
the events. Per node it keeps the protocol state and the `seen` log of every
object the node released or received.

At a tick of awake node `v` at `t`, the engine
1. runs `clock` with `v`'s own and relayed transactions up to `t` (its mempool);
2. runs the due duties one after the other, in `duties` order, each from the
   state the previous one left. A duty whose role does not select `v`'s key is
   skipped: no state change and no candidates (`dutyStep`). A selected duty's
   `act` gives a new state, which the engine applies, and ordered messages. Each
   message `m` becomes a candidate signed with `v`'s own key in its candidate
   role `candidateRole d m`, kept only if that role selects `v`'s key as the
   duty's role does (`signedCandidate`); the candidates go through release (3),
   in order, before the next duty runs;
3. releases a candidate only if every object it carries is already in the
   closure of `seen` (so honest code passes on no object it has not seen);
   it then adds it to `seen` and records it with `recordOwn`;
4. last, builds unsigned gossip from the final state and releases it as in 3.

Same-tick semantics: a duty reads the state after the earlier duties of the
tick, including the `recordOwn` of their released messages (which is how a
node learns that it signed). It gets no other feedback: a selected duty whose
candidates are refused leaves only its own state; an unselected duty leaves
nothing. Duties run only at awake
ticks and at deliveries (which the conditions make only to awake nodes).

At a raw arrival to awake node `v` at `t`, the engine runs `process`, adds the
object to `seen`, then runs the protocol's `deliverDuties t` as in 2–3 and
gossip as in 4, from the processed state: what the delivery makes the node
emit, relay or acknowledge leaves at the delivery's own time, not at the
next tick (which may never come if the node sleeps). The engine passes every
arrival on and buffers none; admission and retries are
the protocol's responsibility. The durable `seen` log is evidence, not a retry queue.
At a restart it runs
`restore` (with the own key) of
`durable`, keeping `seen`. The engine has no slashing protection: whether a
node signs conflicting objects is up to the protocol. `protects` states what
slashing protection would refuse, and `Run.GuardIdle` (`Spec/Model/Guard`)
that a run never has such a candidate, which is how a protocol establishes
non-framing. A node starts in `init` of its own key. Only the
engine evaluates the hash: with every object processed or recorded it passes
the digests of the items in the object's closure. -/

namespace Consensus.ModelB
open Model (Auth Msg Obj Event Public Key SelSpec pubOf)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The protocol that family `F` runs in environment `E`. -/
abbrev protoOf {O : OutputSchema} (F : ProtocolFamily O) (E : Env V) : Protocol (pubOf E) O.Id :=
  F (pubOf E)

/-- A run of family `F` in environment `E`. -/
structure Run {O : OutputSchema} (F : ProtocolFamily O) (E : Env V) where
  /-- The validators compromised by each time (`EnvPoint.faultyAt`): only
  growing, immediate and permanent; a validator in `faultyAt t` is faulty for
  every event stamped `t`. -/
  faultyAt : Time → Finset V
  faultyAt_mono : Monotone faultyAt
  horizon : Time
  events : List (Event V (protoOf F E).Object)
  /-- The PKI: key `k` belongs to validator `key k`. A bijection, so distinct
  keys are distinct validators. -/
  key : Fin (Fintype.card V) ≃ V
  /-- The selection: the keys acting in each role. Admissibility for the
  protocol's `selSpec` is an execution condition (`ExecutionValid.selValid`). -/
  sel : (protoOf F E).Role → Finset (Fin (Fintype.card V))
  /-- The transactions submitted to every node at every time. -/
  submit : V → Time → List Tx
  /-- Transactions relayed by the network, chosen by the scheduler. -/
  relay : V → Time → List Tx
  /-- The hash function: arbitrary, possibly with collisions; evaluated only by
  the engine. -/
  hash : (protoOf F E).Item → Nat
  /-- The proof of membership of each key for each role and body. Any function; nodes meet only the
  values that `membership` gives them. -/
  proof : (protoOf F E).Role → Fin (Fintype.card V) → (protoOf F E).Body → Nat

variable {O : OutputSchema} {F : ProtocolFamily O} {E : Env V}

/-- The environment point of a run. -/
def Run.point (rho : Run F E) : EnvPoint V :=
  ⟨E, rho.faultyAt, rho.faultyAt_mono, rho.horizon, rho.submit⟩

/-- Own submissions and network ingress are indistinguishable to honest code. -/
def Run.inbox (rho : Run F E) (v : V) (t : Time) : List Tx :=
  rho.submit v t ++ rho.relay v t

/-- An engine node: the protocol state and the `seen` log. -/
structure Node {pub : Public} {Out : Type} (P : Protocol pub Out) where
  st : P.State
  seen : List P.Object

/-- The closure of a list of objects: the objects and everything they carry. -/
def closure {pub : Public} {Out : Type} {P : Protocol pub Out} (l : List P.Object) :
    List P.Object :=
  l.flatMap Obj.parts

/-- The digests the engine passes with object `o`: every item in its closure. -/
def digests {pub : Public} {Out : Type} {P : Protocol pub Out} (hash : P.Item → Nat)
    (o : P.Object) : List (P.Item × Nat) :=
  (o.parts.filterMap Obj.item?).map (fun x => (x, hash x))

/-- Release guard: everything the candidate carries is already in the closure
of `seen`. -/
def releasable {pub : Public} {Out : Type} {P : Protocol pub Out} (seen : List P.Object)
    (c : P.Object) : Bool :=
  c.carried.all (fun x => decide (x ∈ closure seen))

/-- Slashing protection, generic over the protocol's `conflicts`: a candidate
signed by the own key `k` fails it if it conflicts with itself or, in either
order, with an object signed by `k` in the closure of `seen`. Other candidates
pass (engine candidates are own-signed or unsigned). The engine does not apply
it; `Run.GuardIdle` (`Spec/Model/Guard`) states that every candidate passes. -/
def protects {pub : Public} {Out : Type} (P : Protocol pub Out) (k : Key pub)
    (seen : List P.Object) (c : P.Object) : Bool :=
  if c.signer? = some k then
    !(P.conflicts c c) &&
      (closure seen).all fun o => o.signer? != some k || !(P.conflicts c o || P.conflicts o c)
  else true

/-- Release candidates in order, for the node with own key `k`: a candidate is
released if it is `releasable`; released objects join `seen` at once, so later
candidates of the same tick are checked against them. The key does not decide a
release; it names the node whose candidates `Run.GuardIdle` checks with
`protects`. -/
def releaseAll {pub : Public} {Out : Type} (P : Protocol pub Out) (hash : P.Item → Nat)
    (k : Key pub) : Node P → List P.Object → Node P × List P.Object
  | nd, [] => (nd, [])
  | nd, c :: cs =>
    if releasable nd.seen c then
      let nd' : Node P := ⟨P.recordOwn nd.st c (digests hash c), nd.seen ++ [c]⟩
      let r := releaseAll P hash k nd' cs
      (r.1, c :: r.2)
    else releaseAll P hash k nd cs

/-- The gossip candidates at time `t` in state `st`: unsigned. -/
def gossipCandidates {pub : Public} {Out : Type} (P : Protocol pub Out) (st : P.State)
    (t : Time) : List P.Object :=
  (P.gossip st t).map (fun mc => .mk .none mc.1 mc.2)

/-- The transactions of `submit` at node `v` at times `0, …, t`; the engine passes `Run.inbox`,
the submitted and the relayed ones. -/
def mempool (submit : V → Time → List Tx) (v : V) (t : Time) : List Tx :=
  if t < 0 then [] else (List.range (t.toNat + 1)).flatMap (fun k => submit v k)

namespace Run

variable (rho : Run F E)

/-- The own key of validator `v`. -/
def ownKey (v : V) : Fin (Fintype.card V) := rho.key.symm v

/-- The validator that signed an object, through the PKI. -/
def signerOf (o : (protoOf F E).Object) : Option V := o.signer?.map rho.key

/-- What node `v` can prove and check about membership: only a selected key's own proof passes. This
assumes that the deployed check is sound and complete; a failure of it is not among
`BindingFailure`. -/
def membership (v : V) : Membership (Fintype.card V) (protoOf F E).Role (protoOf F E).Body where
  own r := if rho.ownKey v ∈ rho.sel r then some (rho.proof r (rho.ownKey v)) else none
  check k r b z := decide (k ∈ rho.sel r ∧ z = rho.proof r k b)

/-- The initial world: every node starts in `init` of its own key and its membership, having seen
nothing. -/
def initWorld (v : V) : Node (protoOf F E) :=
  ⟨(protoOf F E).init (rho.ownKey v) (rho.membership v), []⟩

/-- The ordered candidates of duty `d`, signed with the selected node's own key
in each candidate's signing role. The node must belong to both the duty's selection
and the candidate role's selection; otherwise that candidate is not signed. -/
def signedCandidate (v : V) (d : (protoOf F E).Duty) :
    List (Msg (protoOf F E).Item (protoOf F E).Body × List (protoOf F E).Object) →
      List (protoOf F E).Object := fun candidates =>
  if rho.ownKey v ∈ rho.sel ((protoOf F E).role d) then
    candidates.filterMap fun (m, cs) =>
      let r := (protoOf F E).candidateRole d m
      if rho.ownKey v ∈ rho.sel r then some (.mk (.signed (rho.ownKey v) r) m cs)
      else none
  else []

/-- One selected duty of node `v`: `act`'s state is applied, then its candidates
are released in order. An unselected duty does not execute or mutate state. -/
def dutyStep (v : V) (nd : Node (protoOf F E)) (d : (protoOf F E).Duty) :
    Node (protoOf F E) × List (protoOf F E).Object :=
  if rho.ownKey v ∈ rho.sel ((protoOf F E).role d) then
    let a := (protoOf F E).act nd.st d
    releaseAll (protoOf F E) rho.hash (rho.ownKey v) ⟨a.1, nd.seen⟩ (rho.signedCandidate v d a.2)
  else (nd, [])

/-- The duties `ds` of node `v`, one after the other, in order, from node
`nd`: the final node and what the duties released, in order. -/
def runDuties (v : V) (nd : Node (protoOf F E)) (ds : List (protoOf F E).Duty) :
    Node (protoOf F E) × List (protoOf F E).Object :=
  ds.foldl (fun r d => let s := rho.dutyStep v r.1 d; (s.1, r.2 ++ s.2)) (nd, [])

/-- A tick: the clock (with the node's mempool), then, if awake, the due duties
in order, then gossip from the final state. -/
def tick (nd : Node (protoOf F E)) (v : V) (t : Time) :
    Node (protoOf F E) × List (protoOf F E).Object :=
  let nd₁ : Node (protoOf F E) := ⟨(protoOf F E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩
  if E.awake v t then
    let r := rho.runDuties v nd₁ ((protoOf F E).duties t)
    let g := releaseAll (protoOf F E) rho.hash (rho.ownKey v) r.1
      (gossipCandidates (protoOf F E) r.1.st t)
    (g.1, r.2 ++ g.2)
  else (nd₁, [])

/-- A raw arrival of `o` to node `v` at `t`: `process` and the `seen` entry, then
the delivery duties in order, then gossip from the final state. No awake test:
the conditions deliver only to awake nodes (`ExecutionValid.deliver_awake`).
No dependency test: the protocol owns buffering and admission. -/
def deliver (nd : Node (protoOf F E)) (v : V) (o : (protoOf F E).Object) (t : Time) :
    Node (protoOf F E) × List (protoOf F E).Object :=
  let nd₁ : Node (protoOf F E) :=
    ⟨(protoOf F E).process nd.st o (digests rho.hash o), nd.seen ++ [o]⟩
  let r := rho.runDuties v nd₁ ((protoOf F E).deliverDuties t)
  let g := releaseAll (protoOf F E) rho.hash (rho.ownKey v) r.1
    (gossipCandidates (protoOf F E) r.1.st t)
  (g.1, r.2 ++ g.2)

/-- One event. -/
def step (w : V → Node (protoOf F E)) : Event V (protoOf F E).Object → V → Node (protoOf F E)
  | .tick v t => Function.update w v (rho.tick (w v) v t).1
  | .deliver v o t => Function.update w v (rho.deliver (w v) v o t).1
  | .restart v t =>
      Function.update w v
        ⟨(protoOf F E).restore (rho.ownKey v) ((protoOf F E).durable (w v).st) t, (w v).seen⟩

/-- The world before event `i` (event cut `i`). -/
def stateBefore (i : Nat) : V → Node (protoOf F E) :=
  (rho.events.take i).foldl rho.step rho.initWorld

/-- The objects released by the event at index `i`: by its tick or its
delivery (a restart releases nothing). -/
def releasesAt (i : Nat) : List (protoOf F E).Object :=
  match rho.events[i]? with
  | some (.tick v t) => (rho.tick (rho.stateBefore i v) v t).2
  | some (.deliver v o t) => (rho.deliver (rho.stateBefore i v) v o t).2
  | _ => []

/-- Event `i` is a sending event of node `v` at `t`: its tick at `t`, or a
delivery to it at `t`. -/
def SendsAt (v : V) (i : Nat) (t : Time) : Prop :=
  rho.events[i]? = some (Event.tick v t) ∨
    ∃ o : (protoOf F E).Object, rho.events[i]? = some (Event.deliver v o t)

/-- Node `v` released `o` at `t`: at its tick at `t` or at a delivery to it at
`t`. The send time is the event's own time. -/
def releases (v : V) (o : (protoOf F E).Object) (t : Time) : Prop :=
  ∃ i : Nat, rho.SendsAt v i t ∧ o ∈ rho.releasesAt i

/-- Node `v` received `o` at `t`. -/
def receives (v : V) (o : (protoOf F E).Object) (t : Time) : Prop :=
  ∃ i : Nat, rho.events[i]? = some (Event.deliver v o t)

/-- What node `v` has seen before event cut `i`: the closure of its `seen`
log, i.e. every object it released or received before the cut, with everything
those objects carry (`Run.mem_viewIdx_iff`). -/
def ViewIdx (v : V) (i : Nat) : Set (protoOf F E).Object :=
  {o | o ∈ closure (rho.stateBefore i v).seen}

/-- The time of event cut `i`: the time of its last event (`0` for the empty
cut). -/
def cutTime (i : Nat) : Time :=
  match i with
  | 0 => 0
  | k + 1 => match rho.events[k]? with
    | some e => e.time
    | none => 0

/-- Everything nodes saw while honest: the view of `v` at every cut at whose
time `v` is honest. A later compromise of the observer removes nothing. -/
def Observed : Set (protoOf F E).Object :=
  {o | ∃ v i, i ≤ rho.events.length ∧ rho.point.HonestAt v (rho.cutTime i) ∧
    o ∈ rho.ViewIdx v i}

/-- Output `g` of node `v` at event cut `i`. -/
def readIdx (g : O.Id) (v : V) (i : Nat) : Ledger :=
  (protoOf F E).out g (rho.stateBefore i v).st

end Run

end Consensus.ModelB

end

/-! ## Conditions -/
section


/-! # Conditions (L1)

Conditions on runs speak about the environment, the run data, and what the engine did
(ticks, releases, raw arrivals, restarts). Arrivals enter the protocol's total
`process` handler regardless of dependency readiness; buffering and admission belong
to the protocol, not to execution validity. Participation (readiness, majorities,
fault bounds) is environment vocabulary, defined once in L0
(`Consensus.EnvPoint`) and applied to `Run.point`. -/

namespace Consensus.ModelB
open Model (Auth Msg Obj Event Public Key SelSpec pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    {E : Env V}

namespace Run

variable (rho : Run F E)

/-- Unforgeable signatures: every signed object inside an object delivered at
time `t` whose signer is honest at `t` was released by that signer at an earlier
event. A key compromised by `t` signs anything, including objects that claim an
earlier slot or role: the claimed slot is not the signing time (ordinary keys, no
forward security). A genuine earlier release keeps its provenance after its
signer is compromised. -/
def Unforgeable : Prop :=
  ∀ (i : Nat) (w : V) (o : (protoOf F E).Object) (t : Time),
    rho.events[i]? = some (Event.deliver w o t) →
    ∀ o', Obj.Contains o o' → ∀ u, rho.signerOf o' = some u → u ∉ rho.faultyAt t →
      ∃ (j : Nat) (t' : Time), j < i ∧ rho.SendsAt u j t' ∧ o' ∈ rho.releasesAt j

/-- The run's selection is admissible for every role. -/
def SelValid : Prop := (protoOf F E).SelAdmits rho.sel

/-- Credentials: every signed object inside a delivered object is signed by a key selected for its
role, faulty and compromised signers included (a compromise creates no credential the selection did
not give), unless its body is one for which the model leaves membership to the protocol
(`Protocol.checks`). Each nested object is classified on its own. This is the soundness of the
deployed membership mechanisms (a public committee list, VRF proofs, …) for the bodies that the
protocol does not check. -/
def Credentials : Prop :=
  ∀ (i : Nat) (w : V) (o : (protoOf F E).Object) (t : Time),
    rho.events[i]? = some (Event.deliver w o t) →
    ∀ o', Obj.Contains o o' → ∀ k r, o'.auth = .signed k r →
      (∀ b, o'.msg = .data b → (protoOf F E).checks b = false) → k ∈ rho.sel r

/-- A valid execution.

Schedule: events are in time order, finite, and each at a node honest at the
event's time; every node honest and awake at an integer time of `[0, horizon]`
ticks there (unit ticks). From its compromise on, a node has no engine events:
what it does is adversarial injection (deliveries of the objects its key signs);
its engine state stays where it was and is no longer a read of the property
table. Compromise is neither a wake nor a restart and removes nothing from
another node's `seen`. Sleep: an asleep node has no events; a node honest at a
wake (after time 0) restarts exactly then. Then unforgeable signatures, an admissible selection, and
credentials. -/
structure ExecutionValid : Prop where
  -- Schedule.
  horizon_nonneg : 0 ≤ rho.horizon
  sorted : rho.events.Pairwise Event.keyLe
  nodup : rho.events.Nodup
  in_horizon : ∀ e ∈ rho.events, 0 ≤ e.time ∧ e.time ≤ rho.horizon
  honest_only : ∀ e ∈ rho.events, e.node ∉ rho.faultyAt e.time
  tick_total : ∀ v t, 0 ≤ t → t ≤ rho.horizon → v ∉ rho.faultyAt t →
    E.awake v t = true → Event.tick v t ∈ rho.events
  -- Sleep.
  tick_awake : ∀ v t, Event.tick v t ∈ rho.events → E.awake v t = true
  deliver_awake : ∀ v o t, Event.deliver v o t ∈ rho.events → E.awake v t = true
  restart_at_wake : ∀ v t, Event.restart v t ∈ rho.events → 0 < t ∧ Wakes E v t
  wake_restart : ∀ v t, 0 < t → t ≤ rho.horizon → v ∉ rho.faultyAt t →
    Wakes E v t → Event.restart v t ∈ rho.events
  -- Bindings.
  unforgeable : Unforgeable rho
  selValid : SelValid rho
  credentials : Credentials rho

/-- Schedule and sleep alone: the structural fields of `ExecutionValid`, with
no signature, selection-admissibility or credential binding. -/
structure StructuralValid : Prop where
  horizon_nonneg : 0 ≤ rho.horizon
  sorted : rho.events.Pairwise Event.keyLe
  nodup : rho.events.Nodup
  in_horizon : ∀ e ∈ rho.events, 0 ≤ e.time ∧ e.time ≤ rho.horizon
  honest_only : ∀ e ∈ rho.events, e.node ∉ rho.faultyAt e.time
  tick_total : ∀ v t, 0 ≤ t → t ≤ rho.horizon → v ∉ rho.faultyAt t →
    E.awake v t = true → Event.tick v t ∈ rho.events
  tick_awake : ∀ v t, Event.tick v t ∈ rho.events → E.awake v t = true
  deliver_awake : ∀ v o t, Event.deliver v o t ∈ rho.events → E.awake v t = true
  restart_at_wake : ∀ v t, Event.restart v t ∈ rho.events → 0 < t ∧ Wakes E v t
  wake_restart : ∀ v t, 0 < t → t ≤ rho.horizon → v ∉ rho.faultyAt t →
    Wakes E v t → Event.restart v t ∈ rho.events

/-- A failed execution binding: a delivered forgery, an unsound membership
credential, or an inadmissible selection. For the bodies that the protocol checks itself, a failure
of the deployed check is not among these: `Run.membership` assumes it sound and complete. Selection
is included as a deployment binding, without claiming that committee admissibility itself is
cryptographic.
`SelValid` ranges over every selection role, including slots beyond the horizon.
Selection is external data fixed before execution: its failure is a concrete
fact about the run data, not necessarily an observed event. -/
def BindingFailure : Prop :=
  ¬ rho.Unforgeable ∨ ¬ rho.Credentials ∨ ¬ rho.SelValid

/-- Execution validity splits into exactly the structural conditions and the
three bindings. Both directions enumerate the fields to detect validity drift. -/
theorem executionValid_iff_structuralValid :
    rho.ExecutionValid ↔
      rho.StructuralValid ∧ rho.Unforgeable ∧ rho.Credentials ∧ rho.SelValid := by
  constructor
  · intro h
    rcases h with ⟨horizon, sorted, nodup, within, honest, total, tick, deliver,
      restart, wake, unforgeable, selection, credentials⟩
    exact ⟨⟨horizon, sorted, nodup, within, honest, total, tick, deliver, restart, wake⟩,
      unforgeable, credentials, selection⟩
  · rintro ⟨⟨horizon, sorted, nodup, within, honest, total, tick, deliver, restart, wake⟩,
      unforgeable, credentials, selection⟩
    exact ⟨horizon, sorted, nodup, within, honest, total, tick, deliver, restart, wake,
      unforgeable, selection, credentials⟩

/-- The run's communication log (L0 `CommLog`): engine releases, raw arrivals
and inboxes, independently of handler admission. Network conditions are the L0 ones
(`CommLog.PSync`, `CommLog.SyncUntil`, …) on `rho.point` and `rho.log`. -/
def log : CommLog V (protoOf F E).Object :=
  ⟨rho.releases, rho.receives, rho.inbox, (protoOf F E).isFGAtt⟩

end Run

end Consensus.ModelB

end

/-! ## Gold -/
section
namespace Consensus.GoldL.NodeAsChainShape
open Goldilocks Goldilocks.NodeAsChainShape Blocks Shape
open Model (Msg)
/-- Shape operations with a fixed wire type and an explicit state type. -/
structure Ops (n : Nat) (K I B O State : Type) where
  init : Fin n → ModelB.Membership n (ShapeRole K) B → State
  clock : State → Time → State
  propose : State → Slot → State × Option (ParentRef × I × List (ShapeObj n K I B))
  pollPropose : State → Time → State × Option (ParentRef × Nat × I × List (ShapeObj n K I B))
  poll : State → Time → State × Option (B × List (ShapeObj n K I B))
  pollBatch : State → Time → State × List (B × List (ShapeObj n K I B))
  gossip : State → Time → List (Msg (Header I) B × List (ShapeObj n K I B))
  process : State → ShapeObj n K I B → List (Header I × Nat) → State
  recordOwn : State → ShapeObj n K I B → List (Header I × Nat) → State
  restore : Fin n → State → Time → State
  out : O → State → Chain I

end Consensus.GoldL.NodeAsChainShape
namespace Consensus.GoldL.AsChainShape
open Goldilocks Goldilocks.AsChainShape Blocks Shape
open Consensus.Model (Public Key SelSpec Obj Msg)
open AC (ACParams goldilocksAC Vote Payload)
variable (sp : ACParams)
  {binding : optParam VoteBinding stock}
/-- **The vote authentication a Goldilocks node holds** (installed at `init`, kept across restarts):
`check k r w z` verifies the proof `z` shown with vote data `w` claimed signed by key `k` in role
`r`; `own r w` gives the proof for the node's *own* vote data `w` in role `r` (`none` when its key
is not selected for `r`). -/
structure VoteAuth (n : Nat) (binding : VoteBinding := stock) where
  check : Fin n → ShapeRole binding.Kind → WireVote → Nat → Bool
  own : ShapeRole binding.Kind → WireVote → Option Nat

/-- How a node authenticates votes, from what it can prove and check about membership. A vote's
proof is about its body with the proof itself left out (`0`). A check also asks that the vote data
claims this signer and role. -/
def voteAuth {n : Nat} (m : ModelB.Membership n (ShapeRole binding.Kind) Body) :
    VoteAuth n binding where
  check k r w z := decide (voteClaim n w = some (k, r)) && m.check k r (.vote w 0) z
  own r w := (m.own r).map fun f => f (.vote w 0)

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

variable (sp) in
/-- The node's top-level event a received object stands for, given the digests `hs`: the block,
vote or attestation it is the canonical object of; none for anything else (dropped). -/
noncomputable def canonEvent
    (io : VoteAuth sp.n binding)
    (hs : List (Header Info × Nat)) (o : Wire sp.n (binding := binding)) :
    Option (Node.Event (goldilocksNode sp)) :=
  NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o

open Classical in
/-- Processing one received object through its canonical node handler. A block the call newly
accepts (not held before the call, held after it) and attestations use unsigned relay; a refused
receipt, including a block already held, is not relayed (composition.tex §"Model"); fresh vote
insertions use the signed queue in `apply`. Noncanonical wrappers make no call; their carried
objects are processed separately. -/
noncomputable def processOne (io : VoteAuth sp.n binding) (hs : List (Header Info × Nat))
    (st : State sp (binding := binding)) (o : Wire sp.n (binding := binding)) :
    State sp (binding := binding) :=
  NodeAsChainShape.processOne (wireCodec sp binding io) (nodeAdapter sp binding) hs st o

/-- A block-shaped object: one that says a header item, as a block's canonical object does
(`blockObj`). Every other object is a vote, an attestation or a wrapper body. -/
def BlockShaped : Wire sp.n (binding := binding) → Prop := NodeAsChainShape.BlockShaped

/-- Processing `o` at `st` refuses a block: `o` is block-shaped and either fails the wire checks
(it is no canonical block: `decodeBlock` rejects its signature role, slot, indices, carried
objects, attestations or AC payload), or is a canonical block that `on_block` drops as of a
future slot or that the FG refuses (composition.tex §"Blocks"). -/
def Refuses (io : VoteAuth sp.n binding) (hs : List (Header Info × Nat))
    (st : State sp (binding := binding)) (o : Wire sp.n (binding := binding)) : Prop :=
  NodeAsChainShape.Refuses (wireCodec sp binding io) (nodeAdapter sp binding) hs st o

/-- The objects a delivery of `o` at `st` processes, in preorder, with the state after them: `o`,
then, unless processing `o` refuses a block (`Refuses`), recursively every object it carries, each
from the state its predecessors leave. No handler runs for what a refused block carries, nor for
what a block-shaped object that fails the wire checks carries (composition.tex §"Blocks": the
check drops it with no effect); a later delivery can carry those objects again. Wrappers make no
node call, and their carried objects are processed. A canonical block is
processed before its payload votes and attestations, which receive their own message/attestation
calls when the block is accepted. Thus admitting a payload vote is followed by actual message
processing at the same delivery time, rather than merely adding it to the AC pool. -/
noncomputable def visit (io : VoteAuth sp.n binding) (hs : List (Header Info × Nat)) :
    State sp (binding := binding) → Wire sp.n (binding := binding) →
      List (Wire sp.n (binding := binding)) × State sp (binding := binding) :=
  NodeAsChainShape.visit (wireCodec sp binding io) (nodeAdapter sp binding) hs

/-- `visit` of a list of carried objects, one after the other. -/
noncomputable def visitList (io : VoteAuth sp.n binding) (hs : List (Header Info × Nat)) :
    State sp (binding := binding) → List (Wire sp.n (binding := binding)) →
      List (Wire sp.n (binding := binding)) × State sp (binding := binding) :=
  NodeAsChainShape.visitList (wireCodec sp binding io) (nodeAdapter sp binding) hs

/-- The objects a delivery of `o` at `st` processes (`visit`). -/
noncomputable def delivered (io : VoteAuth sp.n binding) (hs : List (Header Info × Nat))
    (st : State sp (binding := binding)) (o : Wire sp.n (binding := binding)) :
    List (Wire sp.n (binding := binding)) :=
  NodeAsChainShape.delivered (wireCodec sp binding io) (nodeAdapter sp binding) hs st o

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

/-- A restart at time `t`: `𝒜` becomes `ac_restart(𝒜, Φ, t)` (only the locks and the latest
confirmation persist; its emissions are queued), the time is set, no FG update is due. `Σ`, `Λ`,
the queued bodies, the relay queue and the forwarding state are kept. -/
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

/-- The shape's state at the public parameters `pub`: a Goldilocks state at every proof that
`pub` has a validator. The dependence on `1 ≤ n` (which `Params` needs) is thus in the state's
*values*, never in the family's types: `(goldilocks S pub).State` is this function type, `.Body`
is `Body`, `.skel.Kind` is `S.vote.Kind`, and a run's state at `hn` is `st hn : State …` without a
cast. Without a validator there are no keys, no duties with an effect and no outputs. -/
def PubState (S : Setup) (pub : Public) : Type :=
  (hn : 1 ≤ pub.n) → State (S.params pub hn) (binding := S.vote)


open ModelB (ProtocolFamily)
/-- Run a node step that emits something, if there is a validator; else emit `none'`. -/
noncomputable def atNode (S : Setup) (pub : Public) {α : Type} (st : PubState S pub) (none' : α)
    (f : (hn : 1 ≤ pub.n) → State (S.params pub hn) S.vote → State (S.params pub hn) S.vote × α) :
    PubState S pub × α :=
  if hn : 1 ≤ pub.n then (fun _ => (f hn (st hn)).1, (f hn (st hn)).2) else (st, none')

/-- **Goldilocks**, as a protocol of the execution model. -/
noncomputable def goldilocksFamily (S : Setup) : ProtocolFamily schema := fun pub =>
  let slotLen := 4 * pub.ΔAC
  { State := PubState S pub × List Tx
    Durable := PubState S pub
    Role := ShapeRole S.vote.Kind
    Duty := ShapeDuty S.vote.Kind
    Item := Header Info
    Body := Body
    decRole := inferInstance
    decItem := inferInstance
    decBody := inferInstance
    cntItem := inferInstance
    checks := voteBody
    selSpec := fun
      | .proposer _ => .sized 1
      | .duty _ k => S.vote.kindSel pub k
      | .poll => .fixed Finset.univ
    role := fun
      | .propose s _ => .proposer s
      | .act s k => .duty s k
      | .pollPropose _ | .poll _ => .poll
    -- A queued vote is signed in the role of its own slot, whenever it is released.
    candidateRole := fun d m => (S.vote.candidateRole pub.n d m).getD <| match d with
      | .propose s _ => .proposer s
      | .act s k => .duty s k
      | .pollPropose _ | .poll _ => .poll
    participationRole := fun t => S.vote.participationKind.map (.duty (t / slotLen).toNat)
    duties := fun t => if t < 0 then [] else
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
      (if h : 0 < (t / slotLen).toNat ∧ t % slotLen = 0 then [.propose _ h.1] else []) ++
      [.poll t.toNat, .poll t.toNat]
    deliverDuties := fun t => if t < 0 then [] else [.poll t.toNat]
    init := fun k m =>
      (fun hn => (nodeOps (S.params pub hn) S.vote (S.sign pub) (S.release pub)).init k m, [])
    clock := fun st t txs => (fun hn => { st.1 hn with now := t, ticked := false }, txs)
    act := fun st d => match d with
      | .propose s _ =>
        let r := atNode S pub st.1 none fun _ L => propose L s
        ((r.1, st.2), (r.2.map fun (parent, info, cs) =>
          (.item ⟨parent, s, encodeTxs st.2, info⟩, cs)).toList)
      | .pollPropose _ =>
        ((fun hn => { nodeTick (st.1 hn) (S.sign pub) with ticked := true }, st.2), [])
      | .poll t =>
        let r := atNode S pub st.1 [] fun _ L => pollBatch L t (S.release pub)
        ((r.1, st.2), r.2.map fun (b, cs) => (.data b, cs))
      | .act _ _ => (st, [])
    gossip := fun st _ => if hn : 1 ≤ pub.n then
        match (st.1 hn).relayBuf with
        | [] => []
        | cs => [(.data .relay, cs)]
      else []
    process := fun st o hs => (fun hn => process (st.1 hn) o hs, st.2)
    recordOwn := fun st o hs => (fun hn => recordOwn (st.1 hn) o hs, st.2)
    durable := fun st => st.1
    restore := fun k d t => (fun hn => restore k (d hn) t, [])
    out := fun g st =>
      ledgerOf (if hn : 1 ≤ pub.n then outOf (st.1 hn).node (st.1 hn).now g else [])
    conflicts := conflicts (binding := S.vote)
    isFGAtt := isFGAtt (binding := S.vote) }

end Consensus.GoldL.AsChainShape
end

/-! ## Epbs -/
section
namespace Consensus.EpbsGoldilocksB
open EpbsGoldilocks
open Classical in
/-- Direct L1 family. A delivery is buffered only until its first, time-carrying delivery
duty, so signature validation and first receipt stamps use the arrival time. -/
noncomputable def epbsFamily (ep : EpbsParams) : ModelB.ProtocolFamily epbsSchema := fun p =>
  let slot := fun t : Time => (t / (4*p.ΔAC)).toNat
  { State := Family.Local ep p, Durable := Family.Local ep p
    Role := Role, Duty := Duty, Item := Wire.Item p.n, Body := Wire.Body p.n
    decRole := inferInstance, decItem := Classical.decEq _, decBody := Classical.decEq _
    cntItem := inferInstance
    selSpec := selection ep p.n
    role := fun d => match d with
      | .propose s => .proposer s | .offer _ | .release => .builder
      | .attest => .fg | _ => .localDuty
    candidateRole := fun _ m => match m with
      | .item i => .proposer i.slot | .data (.ac m) => Wire.msgRole m
      | .data (.fg _) => .fg | _ => .localDuty
    participationRole := fun t => some (.c1 (slot t))
    duties := fun t => [.tick t] ++
      (if t > 0 ∧ t % (4*p.ΔAC) = 0 then [.propose (slot t)] else []) ++
      (if t % (4*p.ΔAC) = 2*p.ΔAC then [.offer (slot t+1)] else []) ++
      [.receive t,.release,.attest,.retry]
    deliverDuties := fun t => [.receive t,.release]
    init := fun k m => Family.init ep p k fun r => (m.own r).isSome
    clock := fun L t tx => {L with
      time := t, relay := [], atTick := true
      node := {L.node with ac := {L.node.ac with input := Blocks.encodeTxs tx}}}
    act := Family.act
    process := fun L o ds => {L with atTick := false, relay := [], inbox := L.inbox ++ [(o,ds)]}
    recordOwn := Family.recordOwn
    gossip := fun L _ => if L.relay.isEmpty then [] else [(.data .forwarded,L.relay)]
    durable := id
    restore := fun k L t => {L with
      time := t, pending := [], inbox := [], outbox := [], atTick := false
      node := (Goldilocks.Node.restart k L.node t).1}
    out := fun o L => Family.out L o
    conflicts := fun o u => match o.msg,u.msg with
      | .data (.fg a),.data (.fg b) => decide (Goldilocks.FG.slashable a b)
      | _,_ => false
    isFGAtt := Wire.isFGAtt }


end Consensus.EpbsGoldilocksB
end
/-! ## Every run of today is a run of the library text -/
open Lean Elab Tactic Meta in
/-- Close `a = b` by reflexivity, checked by the kernel alone. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)
  replaceMainGoal []
open Consensus Consensus.Model
namespace CoverL
section Sim
variable {O : OutputSchema}

/-- The state operations of the new text for today's protocol `P`. -/
structure SOps {pub : Public} {Out : Type} (P : Protocol pub Out) where
  State : Type
  Durable : Type
  init : Key pub → ModelB.Membership pub.n P.Role P.Body → State
  clock : State → Time → List Tx → State
  act : State → P.Duty → State × List (Msg P.Item P.Body × List P.Object)
  gossip : State → Time → List (Msg P.Item P.Body × List P.Object)
  process : State → P.Object → List (P.Item × Nat) → State
  recordOwn : State → P.Object → List (P.Item × Nat) → State
  durable : State → Durable
  restore : Key pub → Durable → Time → State
  out : Out → State → Ledger

/-- The new protocol: today's wire, roles and duties with the new state operations. -/
abbrev conv {pub : Public} {Out : Type} (P : Protocol pub Out) (X : SOps P) :
    ModelB.Protocol pub Out where
  State := X.State
  Role := P.Role
  Duty := P.Duty
  Item := P.Item
  Body := P.Body
  Durable := X.Durable
  decRole := P.decRole
  decItem := P.decItem
  decBody := P.decBody
  cntItem := P.cntItem
  checks := P.voteBody
  selSpec := P.selSpec
  role := P.role
  candidateRole := P.candidateRole
  participationRole := P.participationRole
  duties := P.duties
  deliverDuties := P.deliverDuties
  init := X.init
  clock := X.clock
  act := X.act
  gossip := X.gossip
  process := X.process
  recordOwn := X.recordOwn
  durable := X.durable
  restore := X.restore
  out := X.out
  conflicts := P.conflicts
  isFGAtt := P.isFGAtt

/-- `ψ` carries today's states to the new ones and commutes with every operation; and the second
release check of today never refuses what the first accepts. -/
structure Hom {pub : Public} {Out : Type} (P : Protocol pub Out) (X : SOps P) where
  ψ : P.State → X.State
  δ : P.Durable → X.Durable
  clock : ∀ s t xs, X.clock (ψ s) t xs = ψ (P.clock s t xs)
  act : ∀ s d, X.act (ψ s) d = (ψ (P.act s d).1, (P.act s d).2)
  gossip : ∀ s t, X.gossip (ψ s) t = P.gossip s t
  process : ∀ s o hs, X.process (ψ s) o hs = ψ (P.process s o hs)
  recordOwn : ∀ s o hs, X.recordOwn (ψ s) o hs = ψ (P.recordOwn s o hs)
  durable : ∀ s, X.durable (ψ s) = δ (P.durable s)
  restore : ∀ k d t, X.restore k (δ d) t = ψ (P.restore k d t)
  out : ∀ g s, X.out g (ψ s) = P.out g s
  dep : ∀ (seen : List P.Object) c, releasable seen c = true →
    P.dependencies.ready (closure seen) c = true

variable {F : ProtocolFamily O} {X : ∀ pub, SOps (F pub)} (H : ∀ pub, Hom (F pub) (X pub))
  {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
abbrev convF (F : ProtocolFamily O) (X : ∀ pub, SOps (F pub)) : ModelB.ProtocolFamily O :=
  fun pub => conv (F pub) (X pub)

/-- Today's run with the proofs `proof` in place of its token issuer and verifier. -/
abbrev runL (r : Run F E)
    (proof : (protoOf F E).Role → Fin (Fintype.card V) → (protoOf F E).Body → Nat) :
    ModelB.Run (convF F X) E where
  faultyAt := r.faultyAt
  faultyAt_mono := r.faultyAt_mono
  horizon := r.horizon
  events := r.events
  key := r.key
  sel := r.sel
  submit := r.submit
  relay := r.relay
  hash := r.hash
  proof := proof

variable (r : Run F E)
  (proof : (protoOf F E).Role → Fin (Fintype.card V) → (protoOf F E).Body → Nat)
/-- A node of today's run, as one of the new run. -/
abbrev nd (n : Node (protoOf F E)) : ModelB.Node (ModelB.protoOf (convF F X) E) :=
  ⟨(H (pubOf E)).ψ n.st, n.seen⟩
local notation "PO" => protoOf F E
local notation "PN" => ModelB.protoOf (convF F X) E
local notation "RN" => runL (X := X) r proof

theorem release_eq (k : Key (pubOf E)) (cs : List (protoOf F E).Object) :
    ∀ n : Node (protoOf F E), ModelB.releaseAll PN r.hash k (nd H n) cs =
      (nd H (releaseAll PO r.hash k n cs).1, (releaseAll PO r.hash k n cs).2) := by
  induction cs with
  | nil => intro n; rfl
  | cons c cs ih =>
    intro n
    have hold : releaseAll PO r.hash k n (c :: cs) =
        if releasable n.seen c && (protoOf F E).dependencies.ready (closure n.seen) c then
          let q := releaseAll PO r.hash k ⟨(PO).recordOwn n.st c (digests r.hash c), n.seen ++ [c]⟩ cs
          (q.1, c :: q.2)
        else releaseAll PO r.hash k n cs := rfl
    have hnew : ModelB.releaseAll PN r.hash k (nd H n) (c :: cs) =
        if releasable n.seen c then
          let q := ModelB.releaseAll PN r.hash k
            ⟨(X (pubOf E)).recordOwn ((H (pubOf E)).ψ n.st) c (digests r.hash c), n.seen ++ [c]⟩ cs
          (q.1, c :: q.2)
        else ModelB.releaseAll PN r.hash k (nd H n) cs := rfl
    rw [hold, hnew]
    by_cases h : releasable n.seen c = true
    · have h2 : (releasable n.seen c && (protoOf F E).dependencies.ready (closure n.seen) c) = true := by
        rw [h, (H (pubOf E)).dep _ _ h]; rfl
      rw [ite_eq_left h, ite_eq_left h2, (H (pubOf E)).recordOwn]
      have := ih ⟨(PO).recordOwn n.st c (digests r.hash c), n.seen ++ [c]⟩
      dsimp only at this ⊢
      rw [this]
    · have h2 : ¬ (releasable n.seen c && (protoOf F E).dependencies.ready (closure n.seen) c) = true := by
        intro q; exact h (by rw [Bool.and_eq_true] at q; exact q.1)
      rw [ite_eq_right h, ite_eq_right h2, ih]

theorem duty_eq (v : V) (d : (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (RN).dutyStep v (nd H n) d = (nd H (r.dutyStep v n d).1, (r.dutyStep v n d).2) := by
  by_cases h : r.ownKey v ∈ r.sel ((protoOf F E).role d)
  · have ho : r.dutyStep v n d = releaseAll PO r.hash (r.ownKey v)
        ⟨((PO).act n.st d).1, n.seen⟩ (r.signedCandidate v d ((PO).act n.st d).2) := ite_eq_left h
    have hn : (RN).dutyStep v (nd H n) d = ModelB.releaseAll PN r.hash (r.ownKey v)
        ⟨((X (pubOf E)).act ((H (pubOf E)).ψ n.st) d).1, n.seen⟩
        (r.signedCandidate v d ((X (pubOf E)).act ((H (pubOf E)).ψ n.st) d).2) := ite_eq_left h
    rw [ho, hn, (H (pubOf E)).act]
    exact release_eq H r _ _ ⟨((PO).act n.st d).1, n.seen⟩
  · have ho : r.dutyStep v n d = (n, []) := ite_eq_right h
    have hn : (RN).dutyStep v (nd H n) d = (nd H n, []) := ite_eq_right h
    rw [ho, hn]

theorem duties_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (RN).runDuties v (nd H n) ds = (nd H (r.runDuties v n ds).1, (r.runDuties v n ds).2) := by
  suffices h : ∀ (ds : List (protoOf F E).Duty) (x : Node (protoOf F E) × List (protoOf F E).Object),
      ds.foldl (fun q d => let s := (RN).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (nd H x.1, x.2) =
      (nd H (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).1,
        (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).2) from
    h ds (n, [])
  intro ds
  induction ds with
  | nil => intro x; rfl
  | cons d ds ih =>
    intro x
    refine Eq.trans ?_ (ih ((r.dutyStep v x.1 d).1, List.append x.2 (r.dutyStep v x.1 d).2))
    exact congrArg (fun s : ModelB.Node PN × List (protoOf F E).Object =>
      ds.foldl (fun q d => let s := (RN).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (s.1, List.append x.2 s.2)) (duty_eq H r proof v d x.1)

theorem finish_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) (t : Time) :
    (let q := (RN).runDuties v (nd H n) ds
     let g := ModelB.releaseAll PN r.hash (r.ownKey v) q.1 (ModelB.gossipCandidates PN q.1.st t)
     (g.1, List.append q.2 g.2)) =
    (let q := r.runDuties v n ds
     let g := releaseAll PO r.hash (r.ownKey v) q.1 (gossipCandidates PO q.1.st t)
     (nd H g.1, List.append q.2 g.2)) := by
  rw [duties_eq H]
  have hg : ModelB.gossipCandidates PN ((H (pubOf E)).ψ (r.runDuties v n ds).1.st) t =
      gossipCandidates PO (r.runDuties v n ds).1.st t := by
    unfold ModelB.gossipCandidates gossipCandidates
    exact congrArg (List.map _) ((H (pubOf E)).gossip _ t)
  dsimp only
  rw [hg]
  exact congrArg (fun g : ModelB.Node PN × List (protoOf F E).Object =>
    (g.1, List.append (r.runDuties v n ds).2 g.2)) (release_eq H r _ _ _)

theorem tick_eq (n : Node (protoOf F E)) (v : V) (t : Time) :
    (RN).tick (nd H n) v t = (nd H (r.tick n v t).1, (r.tick n v t).2) := by
  by_cases h : E.awake v t = true
  · refine Eq.trans (ite_eq_left h) ?_
    refine Eq.trans ?_ (Eq.trans (finish_eq H r proof v ((protoOf F E).duties t)
      ⟨(protoOf F E).clock n.st t (mempool r.inbox v t), n.seen⟩ t) ?_)
    · exact congrArg (fun st : (X (pubOf E)).State =>
        let q := (RN).runDuties v ⟨st, n.seen⟩ ((protoOf F E).duties t)
        let g := ModelB.releaseAll PN r.hash (r.ownKey v) q.1 (ModelB.gossipCandidates PN q.1.st t)
        (g.1, List.append q.2 g.2)) ((H (pubOf E)).clock n.st t (mempool r.inbox v t))
    · exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd H q.1, q.2))
        (show _ = r.tick n v t from (ite_eq_left h).symm)
  · refine Eq.trans (ite_eq_right h) (Eq.trans (congrArg (fun st : (X (pubOf E)).State =>
      ((⟨st, n.seen⟩ : ModelB.Node PN), ([] : List (protoOf F E).Object)))
      ((H (pubOf E)).clock n.st t (mempool r.inbox v t))) ?_)
    exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd H q.1, q.2))
      (show _ = r.tick n v t from (ite_eq_right h).symm)

theorem deliver_eq (n : Node (protoOf F E)) (v : V) (o : (protoOf F E).Object) (t : Time) :
    (RN).deliver (nd H n) v o t = (nd H (r.deliver n v o t).1, (r.deliver n v o t).2) := by
  refine Eq.trans ?_ (finish_eq H r proof v ((protoOf F E).deliverDuties t)
    ⟨(protoOf F E).process n.st o (digests r.hash o), List.append n.seen [o]⟩ t)
  exact congrArg (fun st : (X (pubOf E)).State =>
    let q := (RN).runDuties v ⟨st, List.append n.seen [o]⟩ ((protoOf F E).deliverDuties t)
    let g := ModelB.releaseAll PN r.hash (r.ownKey v) q.1 (ModelB.gossipCandidates PN q.1.st t)
    (g.1, List.append q.2 g.2)) ((H (pubOf E)).process n.st o (digests r.hash o))

variable (hinit : ∀ v, (X (pubOf E)).init (r.ownKey v) ((runL (X := X) r proof).membership v) =
  (H (pubOf E)).ψ ((protoOf F E).init (r.ownKey v) (fun q => decide (r.ownKey v ∈ r.sel q)) (r.voteIO v)))
include hinit

theorem states_eq (i : Nat) (v : V) : (RN).stateBefore i v = nd H (r.stateBefore i v) := by
  have upd : ∀ (w : V → Node (protoOf F E)) (v : V) (x : Node (protoOf F E)),
      Function.update (fun v => nd H (w v)) v (nd H x) = fun u => nd H (Function.update w v x u) := by
    intro w v x; funext u
    by_cases hu : u = v
    · subst hu; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
  have hstep : ∀ (w : V → Node (protoOf F E)) (e : Event V (protoOf F E).Object),
      (RN).step (fun v => nd H (w v)) e = fun v => nd H (r.step w e v) := by
    intro w e
    cases e with
    | tick v t =>
      exact (congrArg (fun q : ModelB.Node PN × List (protoOf F E).Object =>
        Function.update (fun v => nd H (w v)) v q.1) (tick_eq H r proof (w v) v t)).trans (upd w v _)
    | deliver v o t =>
      exact (congrArg (fun q : ModelB.Node PN × List (protoOf F E).Object =>
        Function.update (fun v => nd H (w v)) v q.1) (deliver_eq H r proof (w v) v o t)).trans (upd w v _)
    | restart v t =>
      have hr : (X (pubOf E)).restore (r.ownKey v) ((X (pubOf E)).durable ((H (pubOf E)).ψ (w v).st)) t =
          (H (pubOf E)).ψ ((protoOf F E).restore (r.ownKey v) ((protoOf F E).durable (w v).st) t) := by
        rw [(H (pubOf E)).durable, (H (pubOf E)).restore]
      have h2 := congrArg (fun st : (X (pubOf E)).State =>
        Function.update (fun v => nd H (w v)) v (⟨st, (w v).seen⟩ : ModelB.Node PN)) hr
      exact h2.trans (upd w v ⟨(protoOf F E).restore (r.ownKey v)
        ((protoOf F E).durable (w v).st) t, (w v).seen⟩)
  have h0 : (RN).initWorld = fun v => nd H (r.initWorld v) := by
    funext v
    exact congrArg (fun st => (⟨st, []⟩ : ModelB.Node PN)) (hinit v)
  have fold : ∀ (es : List (Event V (protoOf F E).Object)) (w : V → Node (protoOf F E)),
      es.foldl (RN).step (fun v => nd H (w v)) = fun v => nd H (es.foldl r.step w v) := by
    intro es
    induction es with
    | nil => intro w; rfl
    | cons e es ih =>
      intro w
      exact (congrArg (fun x => es.foldl (RN).step x) (hstep w e)).trans (ih _)
  exact congrFun ((congrArg (fun x => (r.events.take i).foldl (RN).step x) h0).trans (fold _ _)) v

theorem releases_eq (i : Nat) : (RN).releasesAt i = r.releasesAt i := by
  have hs := states_eq H r proof hinit i
  cases h : r.events[i]? with
  | none =>
    have h1 : (RN).releasesAt i = [] := by
      unfold ModelB.Run.releasesAt; rw [show (RN).events[i]? = none from h]
    have h2 : r.releasesAt i = [] := by unfold Run.releasesAt; rw [h]
    exact h1.trans h2.symm
  | some e =>
    cases e with
    | tick v t =>
      have h1 : (RN).releasesAt i = ((RN).tick ((RN).stateBefore i v) v t).2 := by
        unfold ModelB.Run.releasesAt; rw [show (RN).events[i]? = some (.tick v t) from h]
      have h2 : r.releasesAt i = (r.tick (r.stateBefore i v) v t).2 := by
        unfold Run.releasesAt; rw [h]
      refine h1.trans (Eq.trans ?_ h2.symm)
      exact (congrArg (fun n => ((RN).tick n v t).2) (hs v)).trans
        (congrArg Prod.snd (tick_eq H r proof _ v t))
    | deliver v o t =>
      have h1 : (RN).releasesAt i = ((RN).deliver ((RN).stateBefore i v) v o t).2 := by
        unfold ModelB.Run.releasesAt; rw [show (RN).events[i]? = some (.deliver v o t) from h]
      have h2 : r.releasesAt i = (r.deliver (r.stateBefore i v) v o t).2 := by
        unfold Run.releasesAt; rw [h]
      refine h1.trans (Eq.trans ?_ h2.symm)
      exact (congrArg (fun n => ((RN).deliver n v o t).2) (hs v)).trans
        (congrArg Prod.snd (deliver_eq H r proof _ v o t))
    | restart v t =>
      have h1 : (RN).releasesAt i = [] := by
        unfold ModelB.Run.releasesAt; rw [show (RN).events[i]? = some (.restart v t) from h]
      have h2 : r.releasesAt i = [] := by unfold Run.releasesAt; rw [h]
      exact h1.trans h2.symm

/-- **A valid run today is valid in the library text, and nodes send, read and see the same.** -/
theorem cover_of (hv : r.ExecutionValid) :
    (RN).ExecutionValid ∧ (RN).events = r.events ∧
      (∀ i v, (RN).stateBefore i v = nd H (r.stateBefore i v)) ∧
      (∀ i, (RN).releasesAt i = r.releasesAt i) ∧ (RN).log = r.log ∧
      (∀ g v i, (RN).readIdx g v i = r.readIdx g v i) ∧ ∀ v i, (RN).ViewIdx v i = r.ViewIdx v i := by
  have hs := states_eq H r proof hinit
  have hrel := releases_eq H r proof hinit
  refine ⟨?_, rfl, hs, hrel, ?_, fun g v i => ?_, fun v i => ?_⟩
  · refine ⟨hv.horizon_nonneg, hv.sorted, hv.nodup, hv.in_horizon, hv.honest_only, hv.tick_total,
      hv.tick_awake, hv.deliver_awake, hv.restart_at_wake, hv.wake_restart, ?_, hv.selValid,
      hv.credentials.2⟩
    intro i w o t hi o' ho' u hu hh
    obtain ⟨j, t', hj, hs', hr⟩ := hv.unforgeable i w o t hi o' ho' u hu hh
    exact ⟨j, t', hj, hs', by rw [hrel]; exact hr⟩
  · have h : (RN).releases = r.releases := by
      funext v o t
      exact congrArg (fun f : Nat → List (protoOf F E).Object => ∃ i, r.SendsAt v i t ∧ o ∈ f i)
        (funext hrel)
    exact congrArg (fun q => (⟨q, r.receives, r.inbox, (protoOf F E).isFGAtt⟩ :
      CommLog V (protoOf F E).Object)) h
  · exact (congrArg (fun n : ModelB.Node PN => (X (pubOf E)).out g n.st) (hs i v)).trans
      ((H (pubOf E)).out g _)
  · exact congrArg (fun n : ModelB.Node PN => {o : (protoOf F E).Object | o ∈ closure n.seen}) (hs i v)
end Sim
end CoverL
namespace CoverL
section Generic
open Consensus.Goldilocks Consensus.Goldilocks.NodeAsChainShape Blocks Shape
variable {P : Params} {A : NodeAC P} {K I B S S' : Type} [DecidableEq I]
/-- A map of states that commutes with everything an adapter does. -/
structure AHom (D : Adapter A K I B S) (D' : Adapter A K I B S') (ψ : S → S') : Prop where
  self : ∀ s, D'.self (ψ s) = D.self s
  node : ∀ s, D'.node (ψ s) = D.node s
  now : ∀ s, D'.now (ψ s) = D.now s
  setNode : ∀ s n, D'.setNode (ψ s) n = ψ (D.setNode s n)
  setDue : ∀ s b, D'.setDue (ψ s) b = ψ (D.setDue s b)
  wake : ∀ s k t, D'.wake (ψ s) k t = ψ (D.wake s k t)
  applyCuts : ∀ s o q, D'.applyCuts (ψ s) o q = ψ (D.applyCuts s o q)
  relayIf : ∀ s c [Decidable c] o, D'.relayIf (ψ s) c o = ψ (D.relayIf s c o)
  attest : ∀ s n a, D'.attest (ψ s) n a = ψ (D.attest s n a)
  sign : D'.sign = D.sign
variable (C : WireCodec A K I B) {D : Adapter A K I B S} {D' : Adapter A K I B S'} {ψ : S → S'}
  (h : AHom D D' ψ)
include h
theorem processOne_hom (hs) (s : S) (o) :
    processOne C D' hs (ψ s) o = ψ (processOne C D hs s o) := by
  classical
  unfold processOne
  split
  · dsimp only; rw [h.self, h.node, h.now, h.applyCuts]; exact h.relayIf _ _ _
  · rw [h.self, h.node, h.now, h.applyCuts]
  · rw [h.node, h.applyCuts]; exact h.relayIf _ _ _
  · rfl
theorem refuses_hom (hs) (s : S) (o) : Refuses C D' hs (ψ s) o ↔ Refuses C D hs s o := by
  unfold Refuses; rw [h.now, h.node]
mutual
theorem visit_hom (hs) : ∀ (s : S) (o), visit C D' hs (ψ s) o =
    ((visit C D hs s o).1, ψ (visit C D hs s o).2)
  | s, .mk a m cs => by
    rw [visit, visit]
    by_cases hr : Refuses C D hs s (.mk a m cs)
    · rw [if_pos hr, if_pos ((refuses_hom C h hs s _).2 hr), processOne_hom C h]
    · rw [if_neg hr, if_neg (fun q => hr ((refuses_hom C h hs s _).1 q)), processOne_hom C h]
      dsimp only
      rw [visitList_hom hs _ cs]
theorem visitList_hom (hs) : ∀ (s : S) (cs), visitList C D' hs (ψ s) cs =
    ((visitList C D hs s cs).1, ψ (visitList C D hs s cs).2)
  | s, [] => by rw [visitList, visitList]
  | s, c :: cs => by
    rw [visitList, visitList, visit_hom hs s c]
    dsimp only
    rw [visitList_hom hs _ cs]
end
theorem process_hom (s : S) (o hs) : process C D' (ψ s) o hs = ψ (process C D s o hs) := by
  unfold process delivered
  rw [visit_hom C h]
  dsimp only
  generalize (visit C D hs s o).1 = l
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, List.foldl_cons, processOne_hom C h, ih]
omit [DecidableEq I] in
theorem nodeTick_hom (s : S) : nodeTick D' (ψ s) = ψ (nodeTick D s) := by
  unfold nodeTick
  rw [h.now]
  split
  · simp only [h.self, h.node, h.now, h.applyCuts, h.setDue, h.sign]
  · rfl
omit [DecidableEq I] in
theorem propose_hom (s : S) (q) :
    propose C D' (ψ s) q = (ψ (propose C D s q).1, (propose C D s q).2) := by
  unfold propose
  simp only [h.node, h.now, h.setNode]
  split <;> rfl
theorem recordBlock_hom (s : S) (k hd hs) :
    recordBlock C D' (ψ s) k hd hs = ψ (recordBlock C D s k hd hs) := by
  unfold recordBlock
  split
  · simp only [h.self, h.node, h.now, h.applyCuts]
  · rfl
omit [DecidableEq I] in
theorem fgUpdate_hom (s : S) : fgUpdate D' (ψ s) = ψ (fgUpdate D s) := by
  unfold fgUpdate
  simp only [h.self, h.node, h.now, h.setNode, h.setDue]
  split
  · rfl
  · split
    · rfl
    · exact h.attest _ _ _
omit [DecidableEq I] in
theorem restore_hom (k) (s : S) (t) : restore D' k (ψ s) t = ψ (restore D k s t) := by
  unfold restore
  simp only [h.node, h.wake, h.applyCuts, h.setDue]
end Generic

namespace Gold
open Consensus.Goldilocks Consensus.Goldilocks.AsChainShape Blocks Shape
open AC (ACParams)
variable {sp : ACParams} {b : VoteBinding}
/-- Today's Goldilocks state as a state of the library text: the same fields. -/
def ψ (s : State sp b) : GoldL.AsChainShape.State sp b :=
  ⟨s.self, s.node, s.now, s.outbox, s.relayBuf, s.fgDue, s.wrappers, s.forwards, s.voteForwards,
    ⟨s.voteIO.check, s.voteIO.own⟩, s.held, s.ticked⟩
theorem queue_hom (s : State sp b) (B) :
    GoldL.AsChainShape.queueAccepted (ψ s) B = ψ (queueAccepted s B) := by
  unfold GoldL.AsChainShape.queueAccepted queueAccepted
  cases B.parent with
  | none => rfl
  | some root =>
    dsimp only
    have : (ψ s).wrappers = s.wrappers := rfl
    rw [this]
    cases (if root = sp.genesisRoot then some none else (s.wrappers root).map some) <;> rfl
theorem apply_hom (s : State sp b) (o q) :
    GoldL.AsChainShape.apply (ψ s) o q = ψ (apply s o q) := by
  have hf : ∀ (l : List (Cut (goldilocksNode sp))) (s : State sp b),
      l.foldl (fun s c => match c with
        | .fg (.block B true) => GoldL.AsChainShape.queueAccepted s B
        | _ => s) (ψ s) =
      ψ (l.foldl (fun s c => match c with
        | .fg (.block B true) => queueAccepted s B
        | _ => s) s) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons c l ih =>
      intro s
      rw [List.foldl_cons, List.foldl_cons, ← ih]
      congr 1
      cases c with
      | ac ℓ => rfl
      | fg l =>
        cases l with
        | block B acc =>
          cases acc
          · rfl
          · exact queue_hom s B
        | _ => rfl
  unfold GoldL.AsChainShape.apply apply
  dsimp only
  rw [hf]
  rfl
theorem ahom (sign release) : AHom (nodeAdapter sp b sign release)
    (GoldL.AsChainShape.nodeAdapter sp b sign release) ψ where
  self _ := rfl
  node _ := rfl
  now _ := rfl
  setNode _ _ := rfl
  setDue _ _ := rfl
  wake _ _ _ := rfl
  applyCuts := apply_hom
  relayIf s c _ o := by
    change GoldL.AsChainShape.relayIf (ψ s) c o = ψ (relayIf s c o)
    unfold GoldL.AsChainShape.relayIf relayIf
    split <;> rfl
  attest s n a := by
    change (if release s.self s.now then _ else _) = ψ (if release s.self s.now then _ else _)
    split <;> rfl
  sign := rfl

/-- The state operations of the library text, for today's family. -/
noncomputable abbrev X (S : Setup) : ∀ pub, SOps (goldilocksFamily S pub) := fun pub =>
  let N := GoldL.AsChainShape.goldilocksFamily S pub
  { State := N.State, Durable := N.Durable, init := N.init, clock := N.clock, act := N.act
    gossip := N.gossip, process := N.process, recordOwn := N.recordOwn, durable := N.durable
    restore := N.restore, out := N.out }
/-- The library's Goldilocks family is today's wire, roles and duties with these operations. -/
theorem family_eq (S : Setup) :
    GoldL.AsChainShape.goldilocksFamily S = convF (goldilocksFamily S) (X S) := by
  funext pub; kernel_rfl

theorem poll_hom (s : State sp b) (t) (rel) : GoldL.AsChainShape.poll (ψ s) t rel =
    (ψ (poll s t rel).1, (poll s t rel).2) := by
  have hf : GoldL.AsChainShape.fgUpdate (ψ s) rel = ψ (fgUpdate s rel) :=
    fgUpdate_hom (ahom _ rel) s
  have h1 : (if (ψ s).fgDue then GoldL.AsChainShape.fgUpdate (ψ s) rel else ψ s) =
      ψ (if s.fgDue then fgUpdate s rel else s) := by
    rw [hf]; change (if s.fgDue then _ else _) = _; split <;> rfl
  unfold GoldL.AsChainShape.poll poll
  dsimp only
  rw [h1]
  generalize (if s.fgDue then fgUpdate s rel else s) = u
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := u
  cases a4 <;> rfl
theorem pollBatch_hom (s : State sp b) (t) (rel) : GoldL.AsChainShape.pollBatch (ψ s) t rel =
    (ψ (pollBatch s t rel).1, (pollBatch s t rel).2) := by
  have h1 : (if (rel (ψ s).self (ψ s).now && (ψ s).ticked) then
      { ψ s with held := [], node := (ψ s).held.foldl (fun n a => (Node.onAttestation n a).1) (ψ s).node }
      else ψ s) = ψ (if (rel s.self s.now && s.ticked) then
      { s with held := [], node := s.held.foldl (fun n a => (Node.onAttestation n a).1) s.node }
      else s) := by
    change (if (rel s.self s.now && s.ticked) then _ else _) = _; split <;> rfl
  unfold GoldL.AsChainShape.pollBatch pollBatch
  dsimp only
  rw [h1, poll_hom]
  rfl
theorem process_hom' (s : State sp b) (o hs) :
    GoldL.AsChainShape.process (ψ s) o hs = ψ (process s o hs) :=
  process_hom (wireCodec sp b s.voteIO) (ahom _ _) s o hs
theorem recordOwn_hom (s : State sp b) (o hs) :
    GoldL.AsChainShape.recordOwn (ψ s) o hs = ψ (recordOwn s o hs) := by
  obtain ⟨a, m, cs⟩ := o
  cases a with
  | none =>
    cases m with
    | item h => rfl
    | data q => cases q <;> rfl
  | signed k q =>
    cases m with
    | data w => cases q <;> rfl
    | item h =>
      cases q with
      | proposer z =>
        exact recordBlock_hom (wireCodec sp b s.voteIO)
          (ahom (fun _ _ => true) (fun _ _ => true)) s k h hs
      | _ => rfl
theorem atNode_hom (S : Setup) (pub : Public) {α : Type} (st : PubState S pub) (n' : α)
    (f : (hn : 1 ≤ pub.n) → State (S.params pub hn) S.vote → State (S.params pub hn) S.vote × α)
    (f' : (hn : 1 ≤ pub.n) → GoldL.AsChainShape.State (S.params pub hn) S.vote →
      GoldL.AsChainShape.State (S.params pub hn) S.vote × α)
    (hf : ∀ hn s, f' hn (ψ s) = (ψ (f hn s).1, (f hn s).2)) :
    GoldL.AsChainShape.atNode S pub (fun hn => ψ (st hn)) n' f' =
      ((fun hn => ψ ((atNode S pub st n' f).1 hn)), (atNode S pub st n' f).2) := by
  by_cases hn : 1 ≤ pub.n
  · have h1 : GoldL.AsChainShape.atNode S pub (fun hn => ψ (st hn)) n' f' =
      ((fun _ => (f' hn (ψ (st hn))).1), (f' hn (ψ (st hn))).2) := dif_pos hn
    have h2 : atNode S pub st n' f = ((fun _ => (f hn (st hn)).1), (f hn (st hn)).2) := dif_pos hn
    rw [h1, h2, hf]
  · have h1 : GoldL.AsChainShape.atNode S pub (fun hn => ψ (st hn)) n' f' =
      ((fun hn => ψ (st hn)), n') := dif_neg hn
    have h2 : atNode S pub st n' f = (st, n') := dif_neg hn
    rw [h1, h2]
theorem parts_trans {n : ℕ} {R I B : Type} : ∀ (o : Obj n R I B) {x y}, x ∈ o.parts → y ∈ x.parts →
    y ∈ o.parts
  | .mk a m cs, x, y, hx, hy => by
    rw [Obj.parts_eq] at hx ⊢
    rcases List.mem_cons.1 hx with rfl | h
    · rw [Obj.parts_eq] at hy; exact hy
    · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 h
      have : c ∈ cs := hc
      exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, parts_trans c hxc hy⟩)
/-- Today's second release check accepts whatever the first accepts. -/
theorem dep (n : ℕ) (b : VoteBinding) (seen : List (Wire n (binding := b)))
    (c : Wire n (binding := b)) (h : ∀ x ∈ c.carried, x ∈ seen.flatMap Obj.parts) :
    (dependencies n (binding := b)).ready (seen.flatMap Obj.parts) c = true := by
  have down : ∀ {x y : Wire n (binding := b)}, x ∈ seen.flatMap Obj.parts → y ∈ x.parts →
      y ∈ seen.flatMap Obj.parts := by
    intro x y hx hy
    obtain ⟨s, hs, hxs⟩ := List.mem_flatMap.1 hx
    exact List.mem_flatMap.2 ⟨s, hs, parts_trans s hxs hy⟩
  have car : ∀ p ∈ c.parts, ∀ q ∈ p.carried, q ∈ seen.flatMap Obj.parts := by
    intro p hp q hq
    rw [Obj.parts_eq] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h q hq
    · obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.1 hp
      refine down (h x hx) (parts_trans x hpx ?_)
      rw [Obj.parts_eq]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, ?_⟩)
      rw [Obj.parts_eq]; exact List.mem_cons_self
  simp only [dependencies, List.all_eq_true]
  intro p hp
  split
  · rfl
  · rename_i parent he
    refine decide_eq_true (car p hp parent ?_)
    unfold forwardParent? at he
    split at he
    · cases he; exact List.mem_cons_self
    · cases he

noncomputable def hom (S : Setup) (pub : Public) : Hom (goldilocksFamily S pub) (X S pub) where
  ψ s := (fun hn => ψ (s.1 hn), s.2)
  δ d := fun hn => ψ (d hn)
  clock s t xs := rfl
  act s d := by
    cases d with
    | propose q hq =>
      exact congrArg (fun r : GoldL.AsChainShape.PubState S pub ×
          Option (ParentRef × Info × List (Wire pub.n (binding := S.vote))) =>
        ((r.1, s.2), (r.2.map fun (parent, info, cs) =>
          ((.item ⟨parent, q, encodeTxs s.2, info⟩, cs) :
            Msg (Header Info) Body × List (Wire pub.n (binding := S.vote)))).toList))
        (atNode_hom S pub s.1 none (fun _ L => propose L q)
          (fun _ L => GoldL.AsChainShape.propose L q) fun hn L =>
            propose_hom (wireCodec (S.params pub hn) S.vote L.voteIO)
              (ahom (fun _ _ => true) (fun _ _ => true)) L q)
    | pollPropose t =>
      refine Prod.ext (Prod.ext (funext fun hn => ?_) rfl) rfl
      exact congrArg (fun L : GoldL.AsChainShape.State (S.params pub hn) S.vote =>
        ({ L with ticked := true } : GoldL.AsChainShape.State (S.params pub hn) S.vote))
        (nodeTick_hom (ahom (S.sign pub) (fun _ _ => true)) (s.1 hn))
    | poll t =>
      exact congrArg (fun r : GoldL.AsChainShape.PubState S pub ×
          List (Body × List (Wire pub.n (binding := S.vote))) =>
        ((r.1, s.2), r.2.map fun (b, cs) =>
          ((.data b, cs) : Msg (Header Info) Body × List (Wire pub.n (binding := S.vote)))))
        (atNode_hom S pub s.1 [] (fun _ L => pollBatch L t (S.release pub))
          (fun _ L => GoldL.AsChainShape.pollBatch L t (S.release pub)) fun hn L =>
            pollBatch_hom L t (S.release pub))
    | act _ _ => rfl
  gossip s t := rfl
  process s o hs := Prod.ext (funext fun hn => process_hom' (s.1 hn) o hs) rfl
  recordOwn s o hs := Prod.ext (funext fun hn => recordOwn_hom (s.1 hn) o hs) rfl
  durable s := rfl
  restore k d t := Prod.ext (funext fun hn => restore_hom
    (ahom (sp := S.params pub hn) (b := S.vote) (fun _ _ => true) (fun _ _ => true)) k (d hn) t) rfl
  out g s := rfl
  dep seen c h := dep pub.n S.vote seen c fun x hx => by
    unfold releasable at h
    exact of_decide_eq_true (List.all_eq_true.1 h x hx)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
/-- The proof for a vote is today's token for that vote. -/
def proof {S : Setup} (r : Run (goldilocksFamily S) E) :
    (protoOf (goldilocksFamily S) E).Role → Fin (Fintype.card V) →
      (protoOf (goldilocksFamily S) E).Body → Nat := fun q k b => match b with
  | .vote d _ => r.issue (k, q, d)
  | _ => (0 : Nat)

theorem init_eq {S : Setup} (r : Run (goldilocksFamily S) E) (hv : r.VoteVerification) (v : V) :
    (X S (pubOf E)).init (r.ownKey v) ((runL (X := X S) r (proof r)).membership v) =
      (hom S (pubOf E)).ψ ((protoOf (goldilocksFamily S) E).init (r.ownKey v)
        (fun q => decide (r.ownKey v ∈ r.sel q)) (r.voteIO v)) := by
  have hp : (fun q => (((runL (X := X S) r (proof r)).membership v).own q).isSome) =
      fun q => decide (r.ownKey v ∈ r.sel q) := by
    funext q
    change (if r.ownKey v ∈ r.sel q then some _ else none).isSome = _
    by_cases h : r.ownKey v ∈ r.sel q <;> simp [h]
  have hcheck : (GoldL.AsChainShape.voteAuth (binding := S.vote)
      ((runL (X := X S) r (proof r)).membership v)).check = (r.voteIO v).check := by
    funext k q d z
    refine Bool.eq_iff_iff.2 (Iff.trans ?_ (hv.2 k q d z).symm)
    exact Bool.and_eq_true_iff.trans (and_congr decide_eq_true_iff decide_eq_true_iff)
  have hown : (GoldL.AsChainShape.voteAuth (binding := S.vote)
      ((runL (X := X S) r (proof r)).membership v)).own = (r.voteIO v).own := by
    funext q d
    change (if r.ownKey v ∈ r.sel q then some (proof r q (r.ownKey v)) else none).map _ =
      if r.ownKey v ∈ r.sel q then some (r.issue (r.ownKey v, q, d)) else none
    by_cases h : r.ownKey v ∈ r.sel q
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  have hauth := congr (congrArg GoldL.AsChainShape.VoteAuth.mk hcheck) hown
  refine Prod.ext (funext fun hn => ?_) rfl
  let mk := fun (p : ShapeRole S.vote.Kind → Bool)
      (a : GoldL.AsChainShape.VoteAuth (Fintype.card V) S.vote) =>
    (⟨r.ownKey v, Node.initWith (goldilocksNode (S.params (pubOf E) hn))
      (S.vote.installVote p (goldilocksNode (S.params (pubOf E) hn)).initial),
      0, [], [], false, fun _ => none, [], [], a, [], false⟩ :
      GoldL.AsChainShape.State (S.params (pubOf E) hn) S.vote)
  exact congrArg₂ mk hp hauth

/-- **Goldilocks, every setup: every valid run of today is a valid run of the library text**, with
the same events, states (up to `ψ`, which only repacks the two vote functions), messages, log, reads
and views. -/
theorem cover {S : Setup} (r : Run (goldilocksFamily S) E) (hv : r.ExecutionValid) :
    let n := runL (X := X S) r (proof r)
    n.ExecutionValid ∧ n.events = r.events ∧
      (∀ i v, n.stateBefore i v = nd (hom S) (r.stateBefore i v)) ∧
      (∀ i, n.releasesAt i = r.releasesAt i) ∧ n.log = r.log ∧
      (∀ g v i, n.readIdx g v i = r.readIdx g v i) ∧ ∀ v i, n.ViewIdx v i = r.ViewIdx v i :=
  cover_of (hom S) r (proof r) (init_eq r hv.credentials.1) hv
/-- The same, over the library's family by name. -/
theorem cover_lib {S : Setup} (r : Run (goldilocksFamily S) E) (hv : r.ExecutionValid) :
    ∃ n : ModelB.Run (GoldL.AsChainShape.goldilocksFamily S) E, n.ExecutionValid ∧
      n.point = r.point ∧ n.key = r.key ∧ HEq n.log r.log := by
  rw [family_eq S]
  have h := cover r hv
  exact ⟨runL (X := X S) r (proof r), h.1, rfl, rfl, heq_of_eq h.2.2.2.2.1⟩
end Gold

namespace Epbs
open Consensus.EpbsGoldilocks
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
noncomputable abbrev X (ep : EpbsParams) : ∀ pub, SOps (epbsFamily ep pub) := fun pub =>
  let N := EpbsGoldilocksB.epbsFamily ep pub
  { State := N.State, Durable := N.Durable, init := N.init, clock := N.clock, act := N.act
    gossip := N.gossip, process := N.process, recordOwn := N.recordOwn, durable := N.durable
    restore := N.restore, out := N.out }
theorem family_eq (ep : EpbsParams) :
    EpbsGoldilocksB.epbsFamily ep = convF (epbsFamily ep) (X ep) := by
  funext pub; kernel_rfl
noncomputable def hom (ep : EpbsParams) (pub : Public) : Hom (epbsFamily ep pub) (X ep pub) where
  ψ := id
  δ := id
  clock _ _ _ := rfl
  act _ _ := rfl
  gossip _ _ := rfl
  process _ _ _ := rfl
  recordOwn _ _ _ := rfl
  durable _ := rfl
  restore _ _ _ := rfl
  out _ _ := rfl
  dep _ _ _ := rfl
/-- **ePBS, every parameter set**: the same, whatever the proofs. -/
theorem cover {ep : EpbsParams} (r : Run (epbsFamily ep) E) (hv : r.ExecutionValid) (proof) :
    let n := runL (X := X ep) r proof
    n.ExecutionValid ∧ n.events = r.events ∧
      (∀ i v, n.stateBefore i v = nd (hom ep) (r.stateBefore i v)) ∧
      (∀ i, n.releasesAt i = r.releasesAt i) ∧ n.log = r.log ∧
      (∀ g v i, n.readIdx g v i = r.readIdx g v i) ∧ ∀ v i, n.ViewIdx v i = r.ViewIdx v i := by
  refine cover_of (hom ep) r proof (fun v => ?_) hv
  have hp : (fun q => (((runL (X := X ep) r proof).membership v).own q).isSome) =
      fun q => decide (r.ownKey v ∈ r.sel q) := by
    funext q
    change (if r.ownKey v ∈ r.sel q then some _ else none).isSome = _
    by_cases h : r.ownKey v ∈ r.sel q <;> simp [h]
  exact congrArg (Family.init ep (pubOf E) (r.ownKey v)) hp
end Epbs
end CoverL
#print axioms CoverL.Gold.cover
#print axioms CoverL.Gold.cover_lib
#print axioms CoverL.Gold.family_eq
#print axioms CoverL.Epbs.cover
#print axioms CoverL.Epbs.family_eq

set_option pp.funBinderTypes false in
#check @CoverL.Gold.cover
#check @CoverL.Gold.cover_lib
