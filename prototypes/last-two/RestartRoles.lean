import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Spec.Model.System
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fintype.Card
set_option linter.all false
set_option autoImplicit false
namespace Consensus.Model
structure Membership (n : Nat) (Role Body : Type) where
  own : Role → Option (Body → Nat)
  check : Fin n → Role → Body → Nat → Bool

end Consensus.Model
section
namespace Consensus.ModelO
open Model (Auth Msg Obj Event Public Key SelSpec Membership pubOf)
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
  each successful release updates holdings before the next candidate's release check. -/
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
  slow : Obj pub.n Role Item Body → Prop := fun _ => False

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

end Consensus.ModelO
end
section
namespace Consensus.ModelO
open Model (Auth Msg Obj Event Public Key SelSpec Membership pubOf)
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
No test of what the node holds: the protocol owns buffering and admission. -/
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

end Consensus.ModelO
end
section
namespace Consensus.ModelO
open Model (Auth Msg Obj Event Public Key SelSpec Membership pubOf)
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
deployed membership mechanisms (a public committee list, VRF proofs, …) for every body that is not
delegated to the protocol. -/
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
credential, or an inadmissible selection. A malfunction of the check of
delegated bodies (`Protocol.checks`) is not among these: `Run.membership` assumes it sound and
complete. Selection is included as a deployment binding, without claiming that committee
admissibility itself is cryptographic.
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
  ⟨rho.releases, rho.receives, rho.inbox, (protoOf F E).slow⟩

end Run

end Consensus.ModelO
end
section


/-! # The protocol interface (L1)

What a protocol supplies to the execution model: its types, who may act in
each role (closed selection syntax), a state machine, its output ledgers (one
per output identifier of its schema), and its slashing rule. There is no slot,
proposer or block here: a proposer is a role whose selection has one key and
whose duty acts at the proposal time, and blocks are items of the protocol.

Honest code knows the public parameters `n` and `ΔAC`, its own key
(`init` and `restart` receive it) and its own role membership (`init` receives
it). It is not given other nodes' membership, except what `Membership.check` tells it. It never
sees the PKI, the fault profile, the GST, the awake profile, the submission or relay functions, or
the hash function: the engine gives it its own and relayed transactions (at its
ticks) and the digests of the items it receives or signs. Dispatch is engine-side:
a candidate is signed only if the key is selected for both the duty and candidate roles.
Hiding the selection
from honest code buys nothing against the all-knowing adversary, and
the model does not attempt it. -/

namespace Consensus.ModelR
open Model (Auth Msg Obj Event Public Key SelSpec Membership pubOf)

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
  each successful release updates holdings before the next candidate's release check. -/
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
  /-- The state of the node with the given key after a restart at the given time, from its state
  before. What a restart keeps is what this function reads. -/
  restart : Key pub → State → Time → State
  /-- The output ledgers, one per output identifier. -/
  out : Out → State → Ledger
  /-- The slashing rule: two objects that, signed by one validator, convict
  it. -/
  conflicts : Obj pub.n Role Item Body → Obj pub.n Role Item Body → Bool
  /-- The objects that the network may deliver late (`CommLog.slow`, through `Run.log`). They are
  owed only in the healthy regime, within the delay that the protocol advertises
  (`Params.slowDelay`). Every other object is delivered within `ΔAC`. Default: none. -/
  slow : Obj pub.n Role Item Body → Prop := fun _ => False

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

end Consensus.ModelR

end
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
`restart` (with the own key), keeping `seen`. The engine has no slashing protection: whether a
node signs conflicting objects is up to the protocol. `protects` states what
slashing protection would refuse, and `Run.GuardIdle` (`Spec/Model/Guard`)
that a run never has such a candidate, which is how a protocol establishes
non-framing. A node starts in `init` of its own key. Only the
engine evaluates the hash: with every object processed or recorded it passes
the digests of the items in the object's closure. -/

namespace Consensus.ModelR
open Model (Auth Msg Obj Event Public Key SelSpec Membership pubOf)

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
No test of what the node holds: the protocol owns buffering and admission. -/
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
        ⟨(protoOf F E).restart (rho.ownKey v) (w v).st t, (w v).seen⟩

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

end Consensus.ModelR

end
section


/-! # Conditions (L1)

Conditions on runs speak about the environment, the run data, and what the engine did
(ticks, releases, raw arrivals, restarts). Arrivals enter the protocol's total
`process` handler whatever the recipient holds; buffering and admission belong
to the protocol, not to execution validity. Participation (readiness, majorities,
fault bounds) is environment vocabulary, defined once in L0
(`Consensus.EnvPoint`) and applied to `Run.point`. -/

namespace Consensus.ModelR
open Model (Auth Msg Obj Event Public Key SelSpec Membership pubOf)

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
deployed membership mechanisms (a public committee list, VRF proofs, …) for every body that is not
delegated to the protocol. -/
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
credential, or an inadmissible selection. A malfunction of the check of
delegated bodies (`Protocol.checks`) is not among these: `Run.membership` assumes it sound and
complete. Selection is included as a deployment binding, without claiming that committee
admissibility itself is cryptographic.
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
  ⟨rho.releases, rho.receives, rho.inbox, (protoOf F E).slow⟩

end Run

end Consensus.ModelR

end
section


/-! # The protocol interface (L1)

What a protocol supplies to the execution model: its types, who may act in
each role (closed selection syntax), a state machine, its output ledgers (one
per output identifier of its schema), and its slashing rule. There is no slot,
proposer or block here: a proposer is a role whose selection has one key and
whose duty acts at the proposal time, and blocks are items of the protocol.

Honest code knows the public parameters `n` and `ΔAC`, its own key
(`init` and `restart` receive it) and its own role membership (`init` receives
it). It is not given other nodes' membership, except what `Membership.check` tells it. It never
sees the PKI, the fault profile, the GST, the awake profile, the submission or relay functions, or
the hash function: the engine gives it its own and relayed transactions (at its
ticks) and the digests of the items it receives or signs. Dispatch is engine-side:
a candidate is signed only if the key is selected for both the duty and candidate roles.
Hiding the selection
from honest code buys nothing against the all-knowing adversary, and
the model does not attempt it. -/

namespace Consensus.ModelA
open Model (Auth Msg Obj Event Public Key SelSpec Membership pubOf)

/-- A protocol for public parameters `pub`, with output identifiers `Out`. -/
structure Protocol (pub : Public) (Out : Type) : Type 1 where
  State : Type
  /-- Signing roles. A signature binds its role. -/
  Role : Type
  /-- Duties: each executes, at the times `duties` lists it, only when its role (`role`) selects
  the key; each candidate it returns names the role it is signed in (`act`). -/
  Duty : Type
  /-- Items: what the engine hashes (for example block headers). -/
  Item : Type
  /-- Protocol data. -/
  Body : Type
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
  /-- Duty `d`: the new state and ordered candidates, each with the role to sign it in, which may
  differ from the duty's role (a queued vote of an earlier slot). A candidate is signed only if
  both roles select the key; otherwise it is dropped. The duty's role gates execution: an
  unselected duty does not execute. For a selected duty the engine applies
  the state even if candidates are refused. Own membership is known at init;
  there is no release feedback, no fault or awake oracle, and no other nodes'
  membership. A later duty (also within the tick)
  learns of a successful release only through `recordOwn`. A purely local
  step returns `[]`. Candidates are released in list order through `releaseAll`;
  each successful release updates holdings before the next candidate's release check. -/
  act : State → Duty →
    State × List (Role × Msg Item Body × List (Obj pub.n Role Item Body))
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
  /-- The state of the node with the given key after a restart at the given time, from its state
  before. What a restart keeps is what this function reads. -/
  restart : Key pub → State → Time → State
  /-- The output ledgers, one per output identifier. -/
  out : Out → State → Ledger
  /-- The slashing rule: two objects that, signed by one validator, convict
  it. -/
  conflicts : Obj pub.n Role Item Body → Obj pub.n Role Item Body → Bool
  /-- The objects that the network may deliver late (`CommLog.slow`, through `Run.log`). They are
  owed only in the healthy regime, within the delay that the protocol advertises
  (`Params.slowDelay`). Every other object is delivered within `ΔAC`. Default: none. -/
  slow : Obj pub.n Role Item Body → Prop := fun _ => False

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

end Consensus.ModelA

end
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
   message becomes a candidate signed with `v`'s own key in the role that `act`
   returns with it, kept only if that role selects `v`'s key as the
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
`restart` (with the own key), keeping `seen`. The engine has no slashing protection: whether a
node signs conflicting objects is up to the protocol. `protects` states what
slashing protection would refuse, and `Run.GuardIdle` (`Spec/Model/Guard`)
that a run never has such a candidate, which is how a protocol establishes
non-framing. A node starts in `init` of its own key. Only the
engine evaluates the hash: with every object processed or recorded it passes
the digests of the items in the object's closure. -/

namespace Consensus.ModelA
open Model (Auth Msg Obj Event Public Key SelSpec Membership pubOf)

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
    List ((protoOf F E).Role × Msg (protoOf F E).Item (protoOf F E).Body ×
      List (protoOf F E).Object) → List (protoOf F E).Object := fun candidates =>
  if rho.ownKey v ∈ rho.sel ((protoOf F E).role d) then
    candidates.filterMap fun (r, m, cs) =>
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
No test of what the node holds: the protocol owns buffering and admission. -/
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
        ⟨(protoOf F E).restart (rho.ownKey v) (w v).st t, (w v).seen⟩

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

end Consensus.ModelA

end
section


/-! # Conditions (L1)

Conditions on runs speak about the environment, the run data, and what the engine did
(ticks, releases, raw arrivals, restarts). Arrivals enter the protocol's total
`process` handler whatever the recipient holds; buffering and admission belong
to the protocol, not to execution validity. Participation (readiness, majorities,
fault bounds) is environment vocabulary, defined once in L0
(`Consensus.EnvPoint`) and applied to `Run.point`. -/

namespace Consensus.ModelA
open Model (Auth Msg Obj Event Public Key SelSpec Membership pubOf)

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
deployed membership mechanisms (a public committee list, VRF proofs, …) for every body that is not
delegated to the protocol. -/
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
credential, or an inadmissible selection. A malfunction of the check of
delegated bodies (`Protocol.checks`) is not among these: `Run.membership` assumes it sound and
complete. Selection is included as a deployment binding, without claiming that committee
admissibility itself is cryptographic.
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
  ⟨rho.releases, rho.receives, rho.inbox, (protoOf F E).slow⟩

end Run

end Consensus.ModelA

end
section
/-! One `restart` instead of `durable` and `restore`: every old run is a new run. -/
open Consensus
open Consensus.Model (Public Key Obj Msg Event pubOf Membership)
open Consensus.ModelO
namespace CoverR
variable {O : OutputSchema}
/-- An old protocol, in the new form. -/
abbrev conv {pub : Public} {Out : Type} (P : ModelO.Protocol pub Out) : ModelR.Protocol pub Out where
  State := P.State
  Role := P.Role
  Duty := P.Duty
  Item := P.Item
  Body := P.Body
  decRole := P.decRole
  decItem := P.decItem
  decBody := P.decBody
  cntItem := P.cntItem
  checks := P.checks
  selSpec := P.selSpec
  role := P.role
  participationRole := P.participationRole
  duties := P.duties
  deliverDuties := P.deliverDuties
  init := P.init
  clock := P.clock
  gossip := P.gossip
  process := P.process
  recordOwn := P.recordOwn
  out := P.out
  conflicts := P.conflicts
  slow := P.slow
  act := P.act
  candidateRole := P.candidateRole
  restart k s t := P.restore k (P.durable s) t
abbrev convF (F : ModelO.ProtocolFamily O) : ModelR.ProtocolFamily O := fun pub => conv (F pub)

variable {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- The old run `r`, as a run of the new model. -/
abbrev runB (r : Run F E) :
    ModelR.Run (convF F) E where
  faultyAt := r.faultyAt
  faultyAt_mono := r.faultyAt_mono
  horizon := r.horizon
  events := r.events
  key := r.key
  sel := r.sel
  submit := r.submit
  relay := r.relay
  hash := r.hash
  proof := r.proof

variable (r : Run F E)

/-- A node of today's run, as one of the new run. -/
abbrev nd (n : Node (protoOf F E)) : ModelR.Node (ModelR.protoOf (convF F) E) := ⟨n.st, n.seen⟩

theorem release_eq (k : Key (pubOf E)) (cs : List (protoOf F E).Object) :
    ∀ n : Node (protoOf F E),
      ModelR.releaseAll (ModelR.protoOf (convF F) E) r.hash k (nd n) cs =
        (nd (releaseAll (protoOf F E) r.hash k n cs).1, (releaseAll (protoOf F E) r.hash k n cs).2) := by
  induction cs with
  | nil => intro n; rfl
  | cons c cs ih =>
    intro n
    have hold : releaseAll (protoOf F E) r.hash k n (c :: cs) =
        if releasable n.seen c then
          let q := releaseAll (protoOf F E) r.hash k
            ⟨(protoOf F E).recordOwn n.st c (digests r.hash c), n.seen ++ [c]⟩ cs
          (q.1, c :: q.2)
        else releaseAll (protoOf F E) r.hash k n cs := rfl
    have hnew : ModelR.releaseAll (ModelR.protoOf (convF F) E) r.hash k (nd n) (c :: cs) =
        if releasable n.seen c then
          let q := ModelR.releaseAll (ModelR.protoOf (convF F) E) r.hash k
            (nd ⟨(protoOf F E).recordOwn n.st c (digests r.hash c), n.seen ++ [c]⟩) cs
          (q.1, c :: q.2)
        else ModelR.releaseAll (ModelR.protoOf (convF F) E) r.hash k (nd n) cs := rfl
    rw [hold, hnew]
    by_cases h : releasable n.seen c = true
    · rw [ite_eq_left h, ite_eq_left h]; dsimp only; rw [ih]
    · rw [ite_eq_right h, ite_eq_right h, ih]

theorem duty_eq (v : V) (d : (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (runB r).dutyStep v (nd n) d = (nd (r.dutyStep v n d).1, (r.dutyStep v n d).2) := by
  by_cases h : r.ownKey v ∈ r.sel ((protoOf F E).role d)
  · have ho : r.dutyStep v n d = releaseAll (protoOf F E) r.hash (r.ownKey v)
        ⟨((protoOf F E).act n.st d).1, n.seen⟩ (r.signedCandidate v d ((protoOf F E).act n.st d).2) :=
      ite_eq_left h
    have hn : (runB r).dutyStep v (nd n) d =
        ModelR.releaseAll (ModelR.protoOf (convF F) E) r.hash (r.ownKey v)
        (nd ⟨((protoOf F E).act n.st d).1, n.seen⟩)
        (r.signedCandidate v d ((protoOf F E).act n.st d).2) := ite_eq_left h
    rw [ho, hn, release_eq]
  · have ho : r.dutyStep v n d = (n, []) := ite_eq_right h
    have hn : (runB r).dutyStep v (nd n) d = (nd n, []) := ite_eq_right h
    rw [ho, hn]

theorem duties_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (runB r).runDuties v (nd n) ds =
      (nd (r.runDuties v n ds).1, (r.runDuties v n ds).2) := by
  suffices h : ∀ (ds : List (protoOf F E).Duty) (x : Node (protoOf F E) × List (protoOf F E).Object),
      ds.foldl (fun q d => let s := (runB r).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (nd x.1, x.2) =
      (nd (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).1,
        (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).2) from
    h ds (n, [])
  intro ds
  induction ds with
  | nil => intro x; rfl
  | cons d ds ih =>
    intro x
    refine Eq.trans ?_ (ih ((r.dutyStep v x.1 d).1, List.append x.2 (r.dutyStep v x.1 d).2))
    exact congrArg (fun s : ModelR.Node (ModelR.protoOf (convF F) E) × List (protoOf F E).Object =>
      ds.foldl (fun q d => let s := (runB r).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (s.1, List.append x.2 s.2)) (duty_eq r v d x.1)

/-- Duties, then gossip. -/
theorem finish_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) (t : Time) :
    (let q := (runB r).runDuties v (nd n) ds
     let g := ModelR.releaseAll (ModelR.protoOf (convF F) E) r.hash (r.ownKey v) q.1
       (ModelR.gossipCandidates (ModelR.protoOf (convF F) E) q.1.st t)
     (g.1, List.append q.2 g.2)) =
    (let q := r.runDuties v n ds
     let g := releaseAll (protoOf F E) r.hash (r.ownKey v) q.1 (gossipCandidates (protoOf F E) q.1.st t)
     (nd g.1, List.append q.2 g.2)) := by
  rw [duties_eq]
  exact congrArg (fun g : ModelR.Node (ModelR.protoOf (convF F) E) × List (protoOf F E).Object =>
    (g.1, List.append (r.runDuties v n ds).2 g.2)) (release_eq r _ _ _)

theorem tick_eq (n : Node (protoOf F E)) (v : V) (t : Time) :
    (runB r).tick (nd n) v t = (nd (r.tick n v t).1, (r.tick n v t).2) := by
  by_cases h : E.awake v t = true
  · refine Eq.trans (ite_eq_left h) (Eq.trans (finish_eq r v ((protoOf F E).duties t)
      ⟨(protoOf F E).clock n.st t (mempool r.inbox v t), n.seen⟩ t) ?_)
    exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd q.1, q.2))
      (show _ = r.tick n v t from (ite_eq_left h).symm)
  · refine Eq.trans (ite_eq_right h) ?_
    exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd q.1, q.2))
      (show _ = r.tick n v t from (ite_eq_right h).symm)

theorem deliver_eq (n : Node (protoOf F E)) (v : V) (o : (protoOf F E).Object) (t : Time) :
    (runB r).deliver (nd n) v o t = (nd (r.deliver n v o t).1, (r.deliver n v o t).2) :=
  finish_eq r v ((protoOf F E).deliverDuties t)
    ⟨(protoOf F E).process n.st o (digests r.hash o), List.append n.seen [o]⟩ t


/-- Every node is in the same state and has seen the same objects at every cut. -/
theorem states_eq (i : Nat) (v : V) :
    (runB r).stateBefore i v = nd (r.stateBefore i v) := by
  have upd : ∀ (w : V → Node (protoOf F E)) (v : V) (x : Node (protoOf F E)),
      Function.update (fun v => nd (w v)) v (nd x) = fun u => nd (Function.update w v x u) := by
    intro w v x; funext u
    by_cases hu : u = v
    · subst hu; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
  have hstep : ∀ (w : V → Node (protoOf F E)) (e : Event V (protoOf F E).Object),
      (runB r).step (fun v => nd (w v)) e = fun v => nd (r.step w e v) := by
    intro w e
    cases e with
    | tick v t =>
      exact (congrArg (fun q : ModelR.Node (ModelR.protoOf (convF F) E) × List (protoOf F E).Object =>
        Function.update (fun v => nd (w v)) v q.1) (tick_eq r (w v) v t)).trans (upd w v _)
    | deliver v o t =>
      exact (congrArg (fun q : ModelR.Node (ModelR.protoOf (convF F) E) × List (protoOf F E).Object =>
        Function.update (fun v => nd (w v)) v q.1) (deliver_eq r (w v) v o t)).trans
          (upd w v _)
    | restart v t =>
      exact upd w v ⟨(protoOf F E).restore (r.ownKey v) ((protoOf F E).durable (w v).st) t, (w v).seen⟩
  have hinit : (runB r).initWorld = fun v => nd (r.initWorld v) := rfl
  have fold : ∀ (es : List (Event V (protoOf F E).Object)) (w : V → Node (protoOf F E)),
      es.foldl (runB r).step (fun v => nd (w v)) =
        fun v => nd (es.foldl r.step w v) := by
    intro es
    induction es with
    | nil => intro w; rfl
    | cons e es ih =>
      intro w
      exact (congrArg (fun x => es.foldl (runB r).step x) (hstep w e)).trans (ih _)
  have hall : (runB r).stateBefore i = fun v => nd (r.stateBefore i v) :=
    (congrArg (fun x => (r.events.take i).foldl (runB r).step x) hinit).trans (fold _ _)
  exact congrFun hall v

end CoverR
namespace CoverR
section At
variable {O : OutputSchema} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
theorem at_none {F : ProtocolFamily O} (r : Run F E) {i : Nat} (h : r.events[i]? = none) :
    r.releasesAt i = [] := by unfold Run.releasesAt; rw [h]
theorem at_tick {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.tick v t))) :
    r.releasesAt i = (r.tick (r.stateBefore i v) v t).2 := by unfold Run.releasesAt; rw [h]
theorem at_deliver {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {o} {t : Time} (h : r.events[i]? = (some (.deliver v o t))) :
    r.releasesAt i = (r.deliver (r.stateBefore i v) v o t).2 := by unfold Run.releasesAt; rw [h]
theorem at_restart {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.restart v t))) :
    r.releasesAt i = [] := by unfold Run.releasesAt; rw [h]
theorem atB_none {F : ModelR.ProtocolFamily O} (r : ModelR.Run F E) {i : Nat} (h : r.events[i]? = none) :
    r.releasesAt i = [] := by unfold ModelR.Run.releasesAt; rw [h]
theorem atB_tick {F : ModelR.ProtocolFamily O} (r : ModelR.Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.tick v t))) :
    r.releasesAt i = (r.tick (r.stateBefore i v) v t).2 := by unfold ModelR.Run.releasesAt; rw [h]
theorem atB_deliver {F : ModelR.ProtocolFamily O} (r : ModelR.Run F E) {i : Nat} {v : V} {o} {t : Time} (h : r.events[i]? = (some (.deliver v o t))) :
    r.releasesAt i = (r.deliver (r.stateBefore i v) v o t).2 := by unfold ModelR.Run.releasesAt; rw [h]
theorem atB_restart {F : ModelR.ProtocolFamily O} (r : ModelR.Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.restart v t))) :
    r.releasesAt i = [] := by unfold ModelR.Run.releasesAt; rw [h]
end At
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (r : Run F E)
/-- Every event sends the same messages. -/
theorem releases_eq (i : Nat) : (runB r).releasesAt i = r.releasesAt i := by
  have hs := states_eq r i
  cases h : r.events[i]? with
  | none => exact (atB_none (runB r) h).trans (at_none r h).symm
  | some e =>
    cases e with
    | tick v t =>
      refine (atB_tick (runB r) h).trans (Eq.trans ?_ (at_tick r h).symm)
      exact (congrArg (fun n => ((runB r).tick n v t).2) (hs v)).trans
        (congrArg Prod.snd (tick_eq r _ v t))
    | deliver v o t =>
      refine (atB_deliver (runB r) h).trans (Eq.trans ?_ (at_deliver r h).symm)
      exact (congrArg (fun n => ((runB r).deliver n v o t).2) (hs v)).trans
        (congrArg Prod.snd (deliver_eq r _ v o t))
    | restart v t => exact (atB_restart (runB r) h).trans (at_restart r h).symm

/-- What nodes read, what they have seen, and the communication log are the same. -/
theorem observed_eq : (∀ g v i, (runB r).readIdx g v i = r.readIdx g v i) ∧
    (∀ v i, (runB r).ViewIdx v i = r.ViewIdx v i) ∧
    (runB r).log = r.log := by
  refine ⟨fun g v i => ?_, fun v i => ?_, ?_⟩
  · exact congrArg (fun n : ModelR.Node (ModelR.protoOf (convF F) E) => (protoOf F E).out g n.st)
      (states_eq r i v)
  · exact congrArg (fun n : ModelR.Node (ModelR.protoOf (convF F) E) =>
      {o : (protoOf F E).Object | o ∈ closure n.seen}) (states_eq r i v)
  · have hrel : (runB r).releases = r.releases := by
      funext v o t
      exact congrArg (fun f : Nat → List (protoOf F E).Object => ∃ i, r.SendsAt v i t ∧ o ∈ f i)
        (funext (releases_eq r))
    exact congrArg (fun q => (⟨q, r.receives, r.inbox, (protoOf F E).slow⟩ :
      CommLog V (protoOf F E).Object)) hrel

/-- **A valid run of the old model is valid in the new model.** -/
theorem valid_eq (hv : r.ExecutionValid) : (runB r).ExecutionValid := by
  refine ⟨hv.horizon_nonneg, hv.sorted, hv.nodup, hv.in_horizon, hv.honest_only, hv.tick_total,
    hv.tick_awake, hv.deliver_awake, hv.restart_at_wake, hv.wake_restart, ?_, hv.selValid,
    hv.credentials⟩
  intro i w o t hi o' ho' u hu hh
  obtain ⟨j, t', hj, hs, hr⟩ := hv.unforgeable i w o t hi o' ho' u hu hh
  exact ⟨j, t', hj, hs, by rw [releases_eq r]; exact hr⟩

end CoverR
#print axioms CoverR.valid_eq
#print axioms CoverR.observed_eq
#print axioms CoverR.states_eq

end
section
/-! One `restart`, the other direction: every new run is an old run. -/
open Consensus
open Consensus.Model (Public Key Obj Msg Event pubOf Membership)
open Consensus.ModelR
namespace CoverRBack
variable {O : OutputSchema}
/-- An old protocol, in the new form. -/
abbrev conv {pub : Public} {Out : Type} (P : ModelR.Protocol pub Out) : ModelO.Protocol pub Out where
  State := P.State
  Role := P.Role
  Duty := P.Duty
  Item := P.Item
  Body := P.Body
  decRole := P.decRole
  decItem := P.decItem
  decBody := P.decBody
  cntItem := P.cntItem
  checks := P.checks
  selSpec := P.selSpec
  role := P.role
  participationRole := P.participationRole
  duties := P.duties
  deliverDuties := P.deliverDuties
  init := P.init
  clock := P.clock
  gossip := P.gossip
  process := P.process
  recordOwn := P.recordOwn
  out := P.out
  conflicts := P.conflicts
  slow := P.slow
  act := P.act
  candidateRole := P.candidateRole
  Durable := P.State
  durable := id
  restore := P.restart
abbrev convF (F : ModelR.ProtocolFamily O) : ModelO.ProtocolFamily O := fun pub => conv (F pub)

variable {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- The old run `r`, as a run of the new model. -/
abbrev runB (r : Run F E) :
    ModelO.Run (convF F) E where
  faultyAt := r.faultyAt
  faultyAt_mono := r.faultyAt_mono
  horizon := r.horizon
  events := r.events
  key := r.key
  sel := r.sel
  submit := r.submit
  relay := r.relay
  hash := r.hash
  proof := r.proof

variable (r : Run F E)

/-- A node of today's run, as one of the new run. -/
abbrev nd (n : Node (protoOf F E)) : ModelO.Node (ModelO.protoOf (convF F) E) := ⟨n.st, n.seen⟩

theorem release_eq (k : Key (pubOf E)) (cs : List (protoOf F E).Object) :
    ∀ n : Node (protoOf F E),
      ModelO.releaseAll (ModelO.protoOf (convF F) E) r.hash k (nd n) cs =
        (nd (releaseAll (protoOf F E) r.hash k n cs).1, (releaseAll (protoOf F E) r.hash k n cs).2) := by
  induction cs with
  | nil => intro n; rfl
  | cons c cs ih =>
    intro n
    have hold : releaseAll (protoOf F E) r.hash k n (c :: cs) =
        if releasable n.seen c then
          let q := releaseAll (protoOf F E) r.hash k
            ⟨(protoOf F E).recordOwn n.st c (digests r.hash c), n.seen ++ [c]⟩ cs
          (q.1, c :: q.2)
        else releaseAll (protoOf F E) r.hash k n cs := rfl
    have hnew : ModelO.releaseAll (ModelO.protoOf (convF F) E) r.hash k (nd n) (c :: cs) =
        if releasable n.seen c then
          let q := ModelO.releaseAll (ModelO.protoOf (convF F) E) r.hash k
            (nd ⟨(protoOf F E).recordOwn n.st c (digests r.hash c), n.seen ++ [c]⟩) cs
          (q.1, c :: q.2)
        else ModelO.releaseAll (ModelO.protoOf (convF F) E) r.hash k (nd n) cs := rfl
    rw [hold, hnew]
    by_cases h : releasable n.seen c = true
    · rw [ite_eq_left h, ite_eq_left h]; dsimp only; rw [ih]
    · rw [ite_eq_right h, ite_eq_right h, ih]

theorem duty_eq (v : V) (d : (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (runB r).dutyStep v (nd n) d = (nd (r.dutyStep v n d).1, (r.dutyStep v n d).2) := by
  by_cases h : r.ownKey v ∈ r.sel ((protoOf F E).role d)
  · have ho : r.dutyStep v n d = releaseAll (protoOf F E) r.hash (r.ownKey v)
        ⟨((protoOf F E).act n.st d).1, n.seen⟩ (r.signedCandidate v d ((protoOf F E).act n.st d).2) :=
      ite_eq_left h
    have hn : (runB r).dutyStep v (nd n) d =
        ModelO.releaseAll (ModelO.protoOf (convF F) E) r.hash (r.ownKey v)
        (nd ⟨((protoOf F E).act n.st d).1, n.seen⟩)
        (r.signedCandidate v d ((protoOf F E).act n.st d).2) := ite_eq_left h
    rw [ho, hn, release_eq]
  · have ho : r.dutyStep v n d = (n, []) := ite_eq_right h
    have hn : (runB r).dutyStep v (nd n) d = (nd n, []) := ite_eq_right h
    rw [ho, hn]

theorem duties_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (runB r).runDuties v (nd n) ds =
      (nd (r.runDuties v n ds).1, (r.runDuties v n ds).2) := by
  suffices h : ∀ (ds : List (protoOf F E).Duty) (x : Node (protoOf F E) × List (protoOf F E).Object),
      ds.foldl (fun q d => let s := (runB r).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (nd x.1, x.2) =
      (nd (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).1,
        (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).2) from
    h ds (n, [])
  intro ds
  induction ds with
  | nil => intro x; rfl
  | cons d ds ih =>
    intro x
    refine Eq.trans ?_ (ih ((r.dutyStep v x.1 d).1, List.append x.2 (r.dutyStep v x.1 d).2))
    exact congrArg (fun s : ModelO.Node (ModelO.protoOf (convF F) E) × List (protoOf F E).Object =>
      ds.foldl (fun q d => let s := (runB r).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (s.1, List.append x.2 s.2)) (duty_eq r v d x.1)

/-- Duties, then gossip. -/
theorem finish_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) (t : Time) :
    (let q := (runB r).runDuties v (nd n) ds
     let g := ModelO.releaseAll (ModelO.protoOf (convF F) E) r.hash (r.ownKey v) q.1
       (ModelO.gossipCandidates (ModelO.protoOf (convF F) E) q.1.st t)
     (g.1, List.append q.2 g.2)) =
    (let q := r.runDuties v n ds
     let g := releaseAll (protoOf F E) r.hash (r.ownKey v) q.1 (gossipCandidates (protoOf F E) q.1.st t)
     (nd g.1, List.append q.2 g.2)) := by
  rw [duties_eq]
  exact congrArg (fun g : ModelO.Node (ModelO.protoOf (convF F) E) × List (protoOf F E).Object =>
    (g.1, List.append (r.runDuties v n ds).2 g.2)) (release_eq r _ _ _)

theorem tick_eq (n : Node (protoOf F E)) (v : V) (t : Time) :
    (runB r).tick (nd n) v t = (nd (r.tick n v t).1, (r.tick n v t).2) := by
  by_cases h : E.awake v t = true
  · refine Eq.trans (ite_eq_left h) (Eq.trans (finish_eq r v ((protoOf F E).duties t)
      ⟨(protoOf F E).clock n.st t (mempool r.inbox v t), n.seen⟩ t) ?_)
    exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd q.1, q.2))
      (show _ = r.tick n v t from (ite_eq_left h).symm)
  · refine Eq.trans (ite_eq_right h) ?_
    exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd q.1, q.2))
      (show _ = r.tick n v t from (ite_eq_right h).symm)

theorem deliver_eq (n : Node (protoOf F E)) (v : V) (o : (protoOf F E).Object) (t : Time) :
    (runB r).deliver (nd n) v o t = (nd (r.deliver n v o t).1, (r.deliver n v o t).2) :=
  finish_eq r v ((protoOf F E).deliverDuties t)
    ⟨(protoOf F E).process n.st o (digests r.hash o), List.append n.seen [o]⟩ t


/-- Every node is in the same state and has seen the same objects at every cut. -/
theorem states_eq (i : Nat) (v : V) :
    (runB r).stateBefore i v = nd (r.stateBefore i v) := by
  have upd : ∀ (w : V → Node (protoOf F E)) (v : V) (x : Node (protoOf F E)),
      Function.update (fun v => nd (w v)) v (nd x) = fun u => nd (Function.update w v x u) := by
    intro w v x; funext u
    by_cases hu : u = v
    · subst hu; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
  have hstep : ∀ (w : V → Node (protoOf F E)) (e : Event V (protoOf F E).Object),
      (runB r).step (fun v => nd (w v)) e = fun v => nd (r.step w e v) := by
    intro w e
    cases e with
    | tick v t =>
      exact (congrArg (fun q : ModelO.Node (ModelO.protoOf (convF F) E) × List (protoOf F E).Object =>
        Function.update (fun v => nd (w v)) v q.1) (tick_eq r (w v) v t)).trans (upd w v _)
    | deliver v o t =>
      exact (congrArg (fun q : ModelO.Node (ModelO.protoOf (convF F) E) × List (protoOf F E).Object =>
        Function.update (fun v => nd (w v)) v q.1) (deliver_eq r (w v) v o t)).trans
          (upd w v _)
    | restart v t =>
      exact upd w v ⟨(protoOf F E).restart (r.ownKey v) (w v).st t, (w v).seen⟩
  have hinit : (runB r).initWorld = fun v => nd (r.initWorld v) := rfl
  have fold : ∀ (es : List (Event V (protoOf F E).Object)) (w : V → Node (protoOf F E)),
      es.foldl (runB r).step (fun v => nd (w v)) =
        fun v => nd (es.foldl r.step w v) := by
    intro es
    induction es with
    | nil => intro w; rfl
    | cons e es ih =>
      intro w
      exact (congrArg (fun x => es.foldl (runB r).step x) (hstep w e)).trans (ih _)
  have hall : (runB r).stateBefore i = fun v => nd (r.stateBefore i v) :=
    (congrArg (fun x => (r.events.take i).foldl (runB r).step x) hinit).trans (fold _ _)
  exact congrFun hall v

end CoverRBack
namespace CoverRBack
section At
variable {O : OutputSchema} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
theorem at_none {F : ProtocolFamily O} (r : Run F E) {i : Nat} (h : r.events[i]? = none) :
    r.releasesAt i = [] := by unfold Run.releasesAt; rw [h]
theorem at_tick {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.tick v t))) :
    r.releasesAt i = (r.tick (r.stateBefore i v) v t).2 := by unfold Run.releasesAt; rw [h]
theorem at_deliver {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {o} {t : Time} (h : r.events[i]? = (some (.deliver v o t))) :
    r.releasesAt i = (r.deliver (r.stateBefore i v) v o t).2 := by unfold Run.releasesAt; rw [h]
theorem at_restart {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.restart v t))) :
    r.releasesAt i = [] := by unfold Run.releasesAt; rw [h]
theorem atB_none {F : ModelO.ProtocolFamily O} (r : ModelO.Run F E) {i : Nat} (h : r.events[i]? = none) :
    r.releasesAt i = [] := by unfold ModelO.Run.releasesAt; rw [h]
theorem atB_tick {F : ModelO.ProtocolFamily O} (r : ModelO.Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.tick v t))) :
    r.releasesAt i = (r.tick (r.stateBefore i v) v t).2 := by unfold ModelO.Run.releasesAt; rw [h]
theorem atB_deliver {F : ModelO.ProtocolFamily O} (r : ModelO.Run F E) {i : Nat} {v : V} {o} {t : Time} (h : r.events[i]? = (some (.deliver v o t))) :
    r.releasesAt i = (r.deliver (r.stateBefore i v) v o t).2 := by unfold ModelO.Run.releasesAt; rw [h]
theorem atB_restart {F : ModelO.ProtocolFamily O} (r : ModelO.Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.restart v t))) :
    r.releasesAt i = [] := by unfold ModelO.Run.releasesAt; rw [h]
end At
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (r : Run F E)
/-- Every event sends the same messages. -/
theorem releases_eq (i : Nat) : (runB r).releasesAt i = r.releasesAt i := by
  have hs := states_eq r i
  cases h : r.events[i]? with
  | none => exact (atB_none (runB r) h).trans (at_none r h).symm
  | some e =>
    cases e with
    | tick v t =>
      refine (atB_tick (runB r) h).trans (Eq.trans ?_ (at_tick r h).symm)
      exact (congrArg (fun n => ((runB r).tick n v t).2) (hs v)).trans
        (congrArg Prod.snd (tick_eq r _ v t))
    | deliver v o t =>
      refine (atB_deliver (runB r) h).trans (Eq.trans ?_ (at_deliver r h).symm)
      exact (congrArg (fun n => ((runB r).deliver n v o t).2) (hs v)).trans
        (congrArg Prod.snd (deliver_eq r _ v o t))
    | restart v t => exact (atB_restart (runB r) h).trans (at_restart r h).symm

/-- What nodes read, what they have seen, and the communication log are the same. -/
theorem observed_eq : (∀ g v i, (runB r).readIdx g v i = r.readIdx g v i) ∧
    (∀ v i, (runB r).ViewIdx v i = r.ViewIdx v i) ∧
    (runB r).log = r.log := by
  refine ⟨fun g v i => ?_, fun v i => ?_, ?_⟩
  · exact congrArg (fun n : ModelO.Node (ModelO.protoOf (convF F) E) => (protoOf F E).out g n.st)
      (states_eq r i v)
  · exact congrArg (fun n : ModelO.Node (ModelO.protoOf (convF F) E) =>
      {o : (protoOf F E).Object | o ∈ closure n.seen}) (states_eq r i v)
  · have hrel : (runB r).releases = r.releases := by
      funext v o t
      exact congrArg (fun f : Nat → List (protoOf F E).Object => ∃ i, r.SendsAt v i t ∧ o ∈ f i)
        (funext (releases_eq r))
    exact congrArg (fun q => (⟨q, r.receives, r.inbox, (protoOf F E).slow⟩ :
      CommLog V (protoOf F E).Object)) hrel

/-- **A valid run of the old model is valid in the new model.** -/
theorem valid_eq (hv : r.ExecutionValid) : (runB r).ExecutionValid := by
  refine ⟨hv.horizon_nonneg, hv.sorted, hv.nodup, hv.in_horizon, hv.honest_only, hv.tick_total,
    hv.tick_awake, hv.deliver_awake, hv.restart_at_wake, hv.wake_restart, ?_, hv.selValid,
    hv.credentials⟩
  intro i w o t hi o' ho' u hu hh
  obtain ⟨j, t', hj, hs, hr⟩ := hv.unforgeable i w o t hi o' ho' u hu hh
  exact ⟨j, t', hj, hs, by rw [releases_eq r]; exact hr⟩

end CoverRBack
#print axioms CoverRBack.valid_eq
#print axioms CoverRBack.observed_eq
#print axioms CoverRBack.states_eq

end
section
/-! The role of a message comes from `act`: every old run is a new run. -/
open Consensus
open Consensus.Model (Public Key Obj Msg Event pubOf Membership)
open Consensus.ModelR
namespace CoverA
variable {O : OutputSchema}
/-- An old protocol, in the new form. -/
abbrev conv {pub : Public} {Out : Type} (P : ModelR.Protocol pub Out) : ModelA.Protocol pub Out where
  State := P.State
  Role := P.Role
  Duty := P.Duty
  Item := P.Item
  Body := P.Body
  decRole := P.decRole
  decItem := P.decItem
  decBody := P.decBody
  cntItem := P.cntItem
  checks := P.checks
  selSpec := P.selSpec
  role := P.role
  participationRole := P.participationRole
  duties := P.duties
  deliverDuties := P.deliverDuties
  init := P.init
  clock := P.clock
  gossip := P.gossip
  process := P.process
  recordOwn := P.recordOwn
  out := P.out
  conflicts := P.conflicts
  slow := P.slow
  act s d := ((P.act s d).1, (P.act s d).2.map fun mc => (P.candidateRole d mc.1, mc.1, mc.2))
  restart := P.restart
abbrev convF (F : ModelR.ProtocolFamily O) : ModelA.ProtocolFamily O := fun pub => conv (F pub)

variable {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- The old run `r`, as a run of the new model. -/
abbrev runB (r : Run F E) :
    ModelA.Run (convF F) E where
  faultyAt := r.faultyAt
  faultyAt_mono := r.faultyAt_mono
  horizon := r.horizon
  events := r.events
  key := r.key
  sel := r.sel
  submit := r.submit
  relay := r.relay
  hash := r.hash
  proof := r.proof

variable (r : Run F E)

/-- A node of today's run, as one of the new run. -/
abbrev nd (n : Node (protoOf F E)) : ModelA.Node (ModelA.protoOf (convF F) E) := ⟨n.st, n.seen⟩

theorem release_eq (k : Key (pubOf E)) (cs : List (protoOf F E).Object) :
    ∀ n : Node (protoOf F E),
      ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash k (nd n) cs =
        (nd (releaseAll (protoOf F E) r.hash k n cs).1, (releaseAll (protoOf F E) r.hash k n cs).2) := by
  induction cs with
  | nil => intro n; rfl
  | cons c cs ih =>
    intro n
    have hold : releaseAll (protoOf F E) r.hash k n (c :: cs) =
        if releasable n.seen c then
          let q := releaseAll (protoOf F E) r.hash k
            ⟨(protoOf F E).recordOwn n.st c (digests r.hash c), n.seen ++ [c]⟩ cs
          (q.1, c :: q.2)
        else releaseAll (protoOf F E) r.hash k n cs := rfl
    have hnew : ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash k (nd n) (c :: cs) =
        if releasable n.seen c then
          let q := ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash k
            (nd ⟨(protoOf F E).recordOwn n.st c (digests r.hash c), n.seen ++ [c]⟩) cs
          (q.1, c :: q.2)
        else ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash k (nd n) cs := rfl
    rw [hold, hnew]
    by_cases h : releasable n.seen c = true
    · rw [ite_eq_left h, ite_eq_left h]; dsimp only; rw [ih]
    · rw [ite_eq_right h, ite_eq_right h, ih]

theorem signed_eq (v : V) (d : (protoOf F E).Duty)
    (l : List (Msg (protoOf F E).Item (protoOf F E).Body × List (protoOf F E).Object)) :
    (runB r).signedCandidate v d (l.map fun mc => ((protoOf F E).candidateRole d mc.1, mc.1, mc.2)) =
      r.signedCandidate v d l := by
  by_cases h : r.ownKey v ∈ r.sel ((protoOf F E).role d)
  · refine (ite_eq_left h).trans (Eq.trans ?_ (ite_eq_left h).symm)
    exact List.filterMap_map ..
  · exact (ite_eq_right h).trans (ite_eq_right h).symm

theorem duty_eq (v : V) (d : (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (runB r).dutyStep v (nd n) d = (nd (r.dutyStep v n d).1, (r.dutyStep v n d).2) := by
  by_cases h : r.ownKey v ∈ r.sel ((protoOf F E).role d)
  · have ho : r.dutyStep v n d = releaseAll (protoOf F E) r.hash (r.ownKey v)
        ⟨((protoOf F E).act n.st d).1, n.seen⟩ (r.signedCandidate v d ((protoOf F E).act n.st d).2) :=
      ite_eq_left h
    have hn : (runB r).dutyStep v (nd n) d =
        ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash (r.ownKey v)
        (nd ⟨((protoOf F E).act n.st d).1, n.seen⟩)
        ((runB r).signedCandidate v d (((protoOf F E).act n.st d).2.map
          fun mc => ((protoOf F E).candidateRole d mc.1, mc.1, mc.2))) := ite_eq_left h
    rw [ho, hn, signed_eq, release_eq]
  · have ho : r.dutyStep v n d = (n, []) := ite_eq_right h
    have hn : (runB r).dutyStep v (nd n) d = (nd n, []) := ite_eq_right h
    rw [ho, hn]

theorem duties_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (runB r).runDuties v (nd n) ds =
      (nd (r.runDuties v n ds).1, (r.runDuties v n ds).2) := by
  suffices h : ∀ (ds : List (protoOf F E).Duty) (x : Node (protoOf F E) × List (protoOf F E).Object),
      ds.foldl (fun q d => let s := (runB r).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (nd x.1, x.2) =
      (nd (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).1,
        (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).2) from
    h ds (n, [])
  intro ds
  induction ds with
  | nil => intro x; rfl
  | cons d ds ih =>
    intro x
    refine Eq.trans ?_ (ih ((r.dutyStep v x.1 d).1, List.append x.2 (r.dutyStep v x.1 d).2))
    exact congrArg (fun s : ModelA.Node (ModelA.protoOf (convF F) E) × List (protoOf F E).Object =>
      ds.foldl (fun q d => let s := (runB r).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (s.1, List.append x.2 s.2)) (duty_eq r v d x.1)

/-- Duties, then gossip. -/
theorem finish_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) (t : Time) :
    (let q := (runB r).runDuties v (nd n) ds
     let g := ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash (r.ownKey v) q.1
       (ModelA.gossipCandidates (ModelA.protoOf (convF F) E) q.1.st t)
     (g.1, List.append q.2 g.2)) =
    (let q := r.runDuties v n ds
     let g := releaseAll (protoOf F E) r.hash (r.ownKey v) q.1 (gossipCandidates (protoOf F E) q.1.st t)
     (nd g.1, List.append q.2 g.2)) := by
  rw [duties_eq]
  exact congrArg (fun g : ModelA.Node (ModelA.protoOf (convF F) E) × List (protoOf F E).Object =>
    (g.1, List.append (r.runDuties v n ds).2 g.2)) (release_eq r _ _ _)

theorem tick_eq (n : Node (protoOf F E)) (v : V) (t : Time) :
    (runB r).tick (nd n) v t = (nd (r.tick n v t).1, (r.tick n v t).2) := by
  by_cases h : E.awake v t = true
  · refine Eq.trans (ite_eq_left h) (Eq.trans (finish_eq r v ((protoOf F E).duties t)
      ⟨(protoOf F E).clock n.st t (mempool r.inbox v t), n.seen⟩ t) ?_)
    exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd q.1, q.2))
      (show _ = r.tick n v t from (ite_eq_left h).symm)
  · refine Eq.trans (ite_eq_right h) ?_
    exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd q.1, q.2))
      (show _ = r.tick n v t from (ite_eq_right h).symm)

theorem deliver_eq (n : Node (protoOf F E)) (v : V) (o : (protoOf F E).Object) (t : Time) :
    (runB r).deliver (nd n) v o t = (nd (r.deliver n v o t).1, (r.deliver n v o t).2) :=
  finish_eq r v ((protoOf F E).deliverDuties t)
    ⟨(protoOf F E).process n.st o (digests r.hash o), List.append n.seen [o]⟩ t


/-- Every node is in the same state and has seen the same objects at every cut. -/
theorem states_eq (i : Nat) (v : V) :
    (runB r).stateBefore i v = nd (r.stateBefore i v) := by
  have upd : ∀ (w : V → Node (protoOf F E)) (v : V) (x : Node (protoOf F E)),
      Function.update (fun v => nd (w v)) v (nd x) = fun u => nd (Function.update w v x u) := by
    intro w v x; funext u
    by_cases hu : u = v
    · subst hu; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
  have hstep : ∀ (w : V → Node (protoOf F E)) (e : Event V (protoOf F E).Object),
      (runB r).step (fun v => nd (w v)) e = fun v => nd (r.step w e v) := by
    intro w e
    cases e with
    | tick v t =>
      exact (congrArg (fun q : ModelA.Node (ModelA.protoOf (convF F) E) × List (protoOf F E).Object =>
        Function.update (fun v => nd (w v)) v q.1) (tick_eq r (w v) v t)).trans (upd w v _)
    | deliver v o t =>
      exact (congrArg (fun q : ModelA.Node (ModelA.protoOf (convF F) E) × List (protoOf F E).Object =>
        Function.update (fun v => nd (w v)) v q.1) (deliver_eq r (w v) v o t)).trans
          (upd w v _)
    | restart v t =>
      exact upd w v ⟨(protoOf F E).restart (r.ownKey v) (w v).st t, (w v).seen⟩
  have hinit : (runB r).initWorld = fun v => nd (r.initWorld v) := rfl
  have fold : ∀ (es : List (Event V (protoOf F E).Object)) (w : V → Node (protoOf F E)),
      es.foldl (runB r).step (fun v => nd (w v)) =
        fun v => nd (es.foldl r.step w v) := by
    intro es
    induction es with
    | nil => intro w; rfl
    | cons e es ih =>
      intro w
      exact (congrArg (fun x => es.foldl (runB r).step x) (hstep w e)).trans (ih _)
  have hall : (runB r).stateBefore i = fun v => nd (r.stateBefore i v) :=
    (congrArg (fun x => (r.events.take i).foldl (runB r).step x) hinit).trans (fold _ _)
  exact congrFun hall v

end CoverA
namespace CoverA
section At
variable {O : OutputSchema} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
theorem at_none {F : ProtocolFamily O} (r : Run F E) {i : Nat} (h : r.events[i]? = none) :
    r.releasesAt i = [] := by unfold Run.releasesAt; rw [h]
theorem at_tick {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.tick v t))) :
    r.releasesAt i = (r.tick (r.stateBefore i v) v t).2 := by unfold Run.releasesAt; rw [h]
theorem at_deliver {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {o} {t : Time} (h : r.events[i]? = (some (.deliver v o t))) :
    r.releasesAt i = (r.deliver (r.stateBefore i v) v o t).2 := by unfold Run.releasesAt; rw [h]
theorem at_restart {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.restart v t))) :
    r.releasesAt i = [] := by unfold Run.releasesAt; rw [h]
theorem atB_none {F : ModelA.ProtocolFamily O} (r : ModelA.Run F E) {i : Nat} (h : r.events[i]? = none) :
    r.releasesAt i = [] := by unfold ModelA.Run.releasesAt; rw [h]
theorem atB_tick {F : ModelA.ProtocolFamily O} (r : ModelA.Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.tick v t))) :
    r.releasesAt i = (r.tick (r.stateBefore i v) v t).2 := by unfold ModelA.Run.releasesAt; rw [h]
theorem atB_deliver {F : ModelA.ProtocolFamily O} (r : ModelA.Run F E) {i : Nat} {v : V} {o} {t : Time} (h : r.events[i]? = (some (.deliver v o t))) :
    r.releasesAt i = (r.deliver (r.stateBefore i v) v o t).2 := by unfold ModelA.Run.releasesAt; rw [h]
theorem atB_restart {F : ModelA.ProtocolFamily O} (r : ModelA.Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.restart v t))) :
    r.releasesAt i = [] := by unfold ModelA.Run.releasesAt; rw [h]
end At
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (r : Run F E)
/-- Every event sends the same messages. -/
theorem releases_eq (i : Nat) : (runB r).releasesAt i = r.releasesAt i := by
  have hs := states_eq r i
  cases h : r.events[i]? with
  | none => exact (atB_none (runB r) h).trans (at_none r h).symm
  | some e =>
    cases e with
    | tick v t =>
      refine (atB_tick (runB r) h).trans (Eq.trans ?_ (at_tick r h).symm)
      exact (congrArg (fun n => ((runB r).tick n v t).2) (hs v)).trans
        (congrArg Prod.snd (tick_eq r _ v t))
    | deliver v o t =>
      refine (atB_deliver (runB r) h).trans (Eq.trans ?_ (at_deliver r h).symm)
      exact (congrArg (fun n => ((runB r).deliver n v o t).2) (hs v)).trans
        (congrArg Prod.snd (deliver_eq r _ v o t))
    | restart v t => exact (atB_restart (runB r) h).trans (at_restart r h).symm

/-- What nodes read, what they have seen, and the communication log are the same. -/
theorem observed_eq : (∀ g v i, (runB r).readIdx g v i = r.readIdx g v i) ∧
    (∀ v i, (runB r).ViewIdx v i = r.ViewIdx v i) ∧
    (runB r).log = r.log := by
  refine ⟨fun g v i => ?_, fun v i => ?_, ?_⟩
  · exact congrArg (fun n : ModelA.Node (ModelA.protoOf (convF F) E) => (protoOf F E).out g n.st)
      (states_eq r i v)
  · exact congrArg (fun n : ModelA.Node (ModelA.protoOf (convF F) E) =>
      {o : (protoOf F E).Object | o ∈ closure n.seen}) (states_eq r i v)
  · have hrel : (runB r).releases = r.releases := by
      funext v o t
      exact congrArg (fun f : Nat → List (protoOf F E).Object => ∃ i, r.SendsAt v i t ∧ o ∈ f i)
        (funext (releases_eq r))
    exact congrArg (fun q => (⟨q, r.receives, r.inbox, (protoOf F E).slow⟩ :
      CommLog V (protoOf F E).Object)) hrel

/-- **A valid run of the old model is valid in the new model.** -/
theorem valid_eq (hv : r.ExecutionValid) : (runB r).ExecutionValid := by
  refine ⟨hv.horizon_nonneg, hv.sorted, hv.nodup, hv.in_horizon, hv.honest_only, hv.tick_total,
    hv.tick_awake, hv.deliver_awake, hv.restart_at_wake, hv.wake_restart, ?_, hv.selValid,
    hv.credentials⟩
  intro i w o t hi o' ho' u hu hh
  obtain ⟨j, t', hj, hs, hr⟩ := hv.unforgeable i w o t hi o' ho' u hu hh
  exact ⟨j, t', hj, hs, by rw [releases_eq r]; exact hr⟩

end CoverA
#print axioms CoverA.valid_eq
#print axioms CoverA.observed_eq
#print axioms CoverA.states_eq

end

/-! ## The two certified statements about arbitrary protocols, on the new model -/
namespace NewGeneric
open Consensus Consensus.ModelA
open Consensus.Model (Event)
variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O} {E : Env V}
def Served (rho : Run F E) (w : V) (o : (protoOf F E).Object) (d : Time) : Prop :=
  ∃ t', t' ≤ d ∧ (rho.releases w o t' ∨ rho.receives w o t') ∧
    ∀ u, Event.restart w u ∈ rho.events → ¬ (t' < u ∧ u ≤ d)
/-- `HeldIffServed`. -/
theorem held_iff_served (rho : Run F E) (hv : rho.ExecutionValid)
    (o : (protoOf F E).Object) {w : V} {d : Time} (hw : w ∉ rho.faultyAt d) (hd : d ≤ rho.horizon) :
    CommLog.Held rho.point rho.log w o d ↔ Served rho w o d := by
  constructor
  · rintro ⟨t', ht, hs, hn⟩
    refine ⟨t', ht, hs, ?_⟩
    rintro u hu ⟨h₁, h₂⟩
    exact hn u h₁ h₂ (hv.restart_at_wake w u hu).2
  · rintro ⟨t', ht, hs, hn⟩
    refine ⟨t', ht, hs, ?_⟩
    intro u h₁ h₂ hwk
    have ht0 : 0 ≤ t' := by
      rcases hs with ⟨i, hi | ⟨_, hi⟩, -⟩ | ⟨i, hi⟩ <;>
        exact (hv.in_horizon _ (List.mem_of_getElem? hi)).1
    exact hn u (hv.wake_restart w u (lt_of_le_of_lt ht0 h₁) (le_trans h₂ hd)
      (fun hf => hw (rho.faultyAt_mono h₂ hf)) hwk) ⟨h₁, h₂⟩
/-- `LogFaithful`: the tagged log is the engine's communication. -/
theorem log_faithful (rho : Run F E) :
    let L := Model.tagLog (M := fun E => (protoOf F E).Object) E rho.log
    (∀ v o t, L.sent v ⟨E, o⟩ t ↔ rho.releases v o t) ∧
    (∀ v o t, L.recv v ⟨E, o⟩ t ↔ rho.receives v o t) ∧
    (∀ v m t, L.sent v m t ∨ L.recv v m t → ∃ o, m = ⟨E, o⟩) ∧ L.inbox = rho.inbox := by
  refine ⟨fun v o t => ⟨?_, fun h => ⟨o, rfl, h⟩⟩, fun v o t => ⟨?_, fun h => ⟨o, rfl, h⟩⟩, ?_, rfl⟩
  · rintro ⟨o', he, h⟩; cases he; exact h
  · rintro ⟨o', he, h⟩; cases he; exact h
  · rintro v m t (⟨o, he, -⟩ | ⟨o, he, -⟩) <;> exact ⟨o, he⟩
/-- A converted protocol has only today's runs, with the same validity: `runB` is onto. -/
theorem converted_runs {F : ModelR.ProtocolFamily O} (n : Run (CoverA.convF F) E) :
    ∃ r : ModelR.Run F E, n = CoverA.runB r ∧ (n.ExecutionValid ↔ r.ExecutionValid) := by
  let r : ModelR.Run F E := ⟨n.faultyAt, n.faultyAt_mono, n.horizon, n.events, n.key, n.sel, n.submit,
    n.relay, n.hash, n.proof⟩
  refine ⟨r, rfl, fun hv => ?_, CoverA.valid_eq r⟩
  refine ⟨hv.horizon_nonneg, hv.sorted, hv.nodup, hv.in_horizon, hv.honest_only, hv.tick_total,
    hv.tick_awake, hv.deliver_awake, hv.restart_at_wake, hv.wake_restart, ?_, hv.selValid,
    hv.credentials⟩
  intro i w o t hi o' ho' u hu hh
  obtain ⟨j, t', hj, hs, hr⟩ := hv.unforgeable i w o t hi o' ho' u hu hh
  refine ⟨j, t', hj, hs, ?_⟩
  rw [← CoverA.releases_eq r]; exact hr
/-- The signing condition: an object is signed exactly when its duty's and its own role select the key. -/
theorem signed_iff (rho : Run F E) (v : V) (d) (l) (x) :
    x ∈ rho.signedCandidate v d l ↔ rho.ownKey v ∈ rho.sel ((protoOf F E).role d) ∧
      ∃ q m cs, (q, m, cs) ∈ l ∧ rho.ownKey v ∈ rho.sel q ∧ x = .mk (.signed (rho.ownKey v) q) m cs := by
  unfold Run.signedCandidate
  by_cases h : rho.ownKey v ∈ rho.sel ((protoOf F E).role d)
  · simp only [h, if_true, true_and, List.mem_filterMap]
    constructor
    · rintro ⟨⟨q, m, cs⟩, hm, hx⟩
      by_cases hq : rho.ownKey v ∈ rho.sel q
      · simp only [hq, if_true, Option.some.injEq] at hx; exact ⟨q, m, cs, hm, hq, hx.symm⟩
      · simp [hq] at hx
    · rintro ⟨q, m, cs, hm, hq, rfl⟩
      exact ⟨(q, m, cs), hm, by simp [hq]⟩
  · simp [h]
end NewGeneric
#print axioms NewGeneric.held_iff_served
#print axioms NewGeneric.log_faithful
#print axioms NewGeneric.converted_runs
#print axioms NewGeneric.signed_iff
