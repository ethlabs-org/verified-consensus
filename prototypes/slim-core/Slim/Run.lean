module
public import Slim.Protocol

@[expose] public section

/-! # Runs, and the engine that executes them

A run adds to a world what the protocol does not choose: the order of events, who holds which key,
who is selected for each role, which transactions the network relays, and the hash function. The
engine then determines every state and every message of the honest nodes.

* **Tick.** `clock`, then the duties of that time in order, then gossip.
* **Delivery.** `process`, then the delivery duties in order, then gossip.
* **Restart.** `restart`.

A duty runs only at a node selected for its role. A message is signed only if the node is selected
for the message's role, and sent only if the node has already seen everything it carries. The
engine does not stop a node from signing conflicting objects. -/

namespace Slim

open Consensus.Model (Obj Msg)

/-- Something the scheduler does to a node. -/
inductive Event (V Object : Type) where
  | tick (v : V) (t : Time)
  | deliver (v : V) (o : Object) (t : Time)
  | restart (v : V) (t : Time)

namespace Event
variable {V Object : Type}

def time : Event V Object → Time
  | tick _ t | deliver _ _ t | restart _ t => t

def node : Event V Object → V
  | tick v _ | deliver v _ _ | restart v _ => v

/-- At one time, restarts come first, then ticks, then deliveries. -/
def phase : Event V Object → Nat
  | restart _ _ => 0
  | tick _ _ => 1
  | deliver _ _ _ => 2

def Before (e f : Event V Object) : Prop :=
  e.time < f.time ∨ (e.time = f.time ∧ e.phase ≤ f.phase)

end Event

/-- An honest node: its protocol state and every object it sent or received. -/
structure Node {pub : Public} {Out : Type} (P : Protocol pub Out) where
  st : P.State
  seen : List P.Object

section Engine
variable {pub : Public} {Out : Type} (P : Protocol pub Out) (hash : P.Item → Nat)

/-- The objects in `l` and everything they carry, at any depth. -/
def closure {P : Protocol pub Out} (l : List P.Object) : List P.Object := l.flatMap Obj.parts

/-- Every item in `o`, with its digest. -/
def digests {P : Protocol pub Out} (hash : P.Item → Nat) (o : P.Object) : List (P.Item × Nat) :=
  (o.parts.filterMap Obj.item?).map fun x => (x, hash x)

/-- Send the candidates in order, skipping those that carry something the node has not seen. -/
def sendAll : Node P → List P.Object → Node P × List P.Object
  | nd, [] => (nd, [])
  | nd, c :: cs =>
    if ∀ x ∈ c.carried, x ∈ closure nd.seen then
      let r := sendAll ⟨P.recordOwn nd.st c (digests hash c), nd.seen ++ [c]⟩ cs
      (r.1, c :: r.2)
    else sendAll nd cs

/-- Run the duties in order at the node with key `k` selected for the roles `mine`. -/
def runDuties (k : Fin pub.n) (mine : P.Role → Bool) :
    Node P → List P.Duty → Node P × List P.Object
  | nd, [] => (nd, [])
  | nd, d :: ds =>
    if mine (P.role d) then
      let a := P.act nd.st d
      let s := sendAll P hash ⟨a.1, nd.seen⟩
        ((a.2.filter fun m => mine m.1).map fun m => .mk (.signed k m.1) m.2.1 m.2.2)
      let r := runDuties k mine s.1 ds
      (r.1, s.2 ++ r.2)
    else runDuties k mine nd ds

/-- Run the duties, then gossip. -/
def finish (k : Fin pub.n) (mine : P.Role → Bool) (nd : Node P) (ds : List P.Duty) (t : Time) :
    Node P × List P.Object :=
  let r := runDuties P hash k mine nd ds
  let g := sendAll P hash r.1 ((P.gossip r.1.st t).map fun m => .mk .none m.1 m.2)
  (g.1, r.2 ++ g.2)

end Engine

variable {V : Type} [Fintype V] [DecidableEq V]

/-- What honest code knows in advance about world `W`. -/
abbrev World.pub (W : World V) : Public := ⟨Fintype.card V, W.Δ, W.Δ_pos⟩

variable {O : OutputSchema}

/-- A run of protocol family `F` in world `W`. -/
structure Run (F : ProtocolFamily O) (W : World V) where
  events : List (Event V (F W.pub).Object)
  /-- Who holds each key. -/
  key : Fin (Fintype.card V) ≃ V
  /-- The keys selected for each role. -/
  sel : (F W.pub).Role → Finset (Fin (Fintype.card V))
  /-- The proof of membership in a role that each selected key can show for a message. -/
  proof : (F W.pub).Role → Fin (Fintype.card V) → (F W.pub).Body → Nat
  /-- The transactions the network passes on to each node. -/
  relay : V → Time → List Tx
  /-- Any function. Honest nodes see only the digests of items they receive or send. -/
  hash : (F W.pub).Item → Nat

namespace Run

variable {F : ProtocolFamily O} {W : World V} (rho : Run F W)

/-- The messages of this run. -/
abbrev Object (_ : Run F W) : Type := (F W.pub).Object

/-- The transactions node `v` receives at `t`. -/
def inbox (v : V) (t : Time) : List Tx := W.submit v t ++ rho.relay v t

/-- The roles node `v` is selected for. -/
def mine (v : V) (r : (F W.pub).Role) : Bool := decide (rho.key.symm v ∈ rho.sel r)

/-- What node `v` can prove and check: only a selected key's own proof passes. -/
def membership (v : V) : Membership (Fintype.card V) (F W.pub).Role (F W.pub).Body where
  own r := if rho.mine v r then some (rho.proof r (rho.key.symm v)) else none
  check k r b z := decide (k ∈ rho.sel r ∧ z = rho.proof r k b)

/-- What an event does at its node, and what the node sends. -/
def react (nd : Node (F W.pub)) : Event V rho.Object → Node (F W.pub) × List rho.Object
  | .tick v t =>
    let txs := (List.range (t.toNat + 1)).flatMap fun s => rho.inbox v s
    finish _ rho.hash (rho.key.symm v) (rho.mine v) ⟨(F W.pub).clock nd.st t txs, nd.seen⟩
      ((F W.pub).duties t) t
  | .deliver v o t =>
    finish _ rho.hash (rho.key.symm v) (rho.mine v)
      ⟨(F W.pub).process nd.st o (digests rho.hash o), nd.seen ++ [o]⟩ ((F W.pub).deliverDuties t) t
  | .restart v t => (⟨(F W.pub).restart (rho.key.symm v) nd.st t, nd.seen⟩, [])

/-- Every node before event `i`. -/
def nodes (i : Nat) : V → Node (F W.pub) :=
  (rho.events.take i).foldl (fun w e => Function.update w e.node (rho.react (w e.node) e).1)
    fun v => ⟨(F W.pub).init (rho.key.symm v) (rho.membership v), []⟩

/-- What event `i` sends. -/
def sentAt (i : Nat) : List rho.Object :=
  match rho.events[i]? with
  | some e => (rho.react (rho.nodes i e.node) e).2
  | none => []

/-- Node `v` sent `o` at `t`. -/
def Sent (v : V) (o : rho.Object) (t : Time) : Prop :=
  ∃ i e, rho.events[i]? = some e ∧ e.node = v ∧ e.time = t ∧ o ∈ rho.sentAt i

/-- Node `v` received `o` at `t`. -/
def Received (v : V) (o : rho.Object) (t : Time) : Prop := .deliver v o t ∈ rho.events

/-- The time of cut `i`, which is the state after the first `i` events. -/
def cutTime : Nat → Time
  | 0 => 0
  | i + 1 => (rho.events[i]?.map Event.time).getD 0

/-- The ledger `g` that node `v` shows at cut `i`. -/
def read (g : O.Id) (v : V) (i : Nat) : Ledger := (F W.pub).out g (rho.nodes i v).st

/-- The last cut at a time up to `t`. -/
def lastCut (t : Time) : Nat := Nat.findGreatest (fun i => rho.cutTime i ≤ t) rho.events.length

/-- Everything node `v` has seen at cut `i`. -/
def View (v : V) (i : Nat) : Set rho.Object := {o | o ∈ closure (rho.nodes i v).seen}

/-- Everything nodes saw while honest, up to `d`. -/
def Evidence (d : Time) : Set rho.Object :=
  {o | ∃ v i, i ≤ rho.events.length ∧ rho.cutTime i ≤ d ∧ W.HonestAt v (rho.cutTime i) ∧
    o ∈ rho.View v i}

/-- Two objects in `A`, both signed by `v`, break the slashing rule. -/
def Slashable (A : Set rho.Object) (v : V) : Prop :=
  ∃ o ∈ A, ∃ o' ∈ A, o.signer?.map rho.key = some v ∧ o'.signer?.map rho.key = some v ∧
    (F W.pub).conflicts o o' = true

/-- Honest nodes saw two different items with one digest. -/
def HashCollision : Prop :=
  ∃ x y, x ≠ y ∧ rho.hash x = rho.hash y ∧
    (∃ o ∈ rho.Evidence W.horizon, o.item? = some x) ∧
    ∃ o ∈ rho.Evidence W.horizon, o.item? = some y

end Run

end Slim

end
