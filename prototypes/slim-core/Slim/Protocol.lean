module
public import Mathlib.Basic.Countable.Defs
public import Slim.Problem
public import ConsensusLean.Spec.Model.Objects

@[expose] public section

/-! # What a protocol supplies

A protocol is a state machine with signing roles. It knows the number of validators, the message
delay, its own key and its own roles. It never sees who holds another key, who else is selected,
who is faulty or awake, when the network recovers, or the hash function. There is no slot, proposer
or block here: a proposer is a role held by one key, and a block is an item. -/

namespace Slim

open Consensus.Model (Obj Msg)

/-- What honest code may know about the run in advance. -/
structure Public where
  n : Nat
  Δ : Time
  Δ_pos : 0 < Δ

/-- Who may act in a role: a fixed set of keys, or some `m` keys chosen by the run (all if there are
fewer). -/
inductive SelSpec (n : Nat) where
  | fixed (S : Finset (Fin n))
  | sized (m : Nat)

/-- `S` is an allowed choice. -/
def SelSpec.Admits {n : Nat} : SelSpec n → Finset (Fin n) → Prop
  | .fixed T, S => S = T
  | .sized m, S => S.card = min m n

/-- What a node can do about role membership: in a role it is selected for, prove its membership for
each message it signs; and check the proof that key `k` shows for a message in a role. It cannot ask
who is selected. -/
structure Membership (n : Nat) (Role Body : Type) where
  own : Role → Option (Body → Nat)
  check : Fin n → Role → Body → Nat → Bool

/-- A protocol with ledgers `Out`. -/
structure Protocol (pub : Public) (Out : Type) : Type 1 where
  State : Type
  /-- Signing roles. A signature binds its role. -/
  Role : Type
  /-- Steps a node takes. -/
  Duty : Type
  /-- Data the engine hashes, such as block headers. -/
  Item : Type
  /-- Other message data. -/
  Body : Type
  [decRole : DecidableEq Role]
  [decItem : DecidableEq Item]
  [decBody : DecidableEq Body]
  /-- An injective hash exists. -/
  [cntItem : Countable Item]
  /-- Who may act in each role. -/
  selSpec : Role → SelSpec pub.n
  /-- The messages whose membership proof the protocol checks itself. Any other object with an
  unselected signer never arrives (`Run.Credentials`). -/
  checks : Body → Bool := fun _ => false
  /-- The role a node needs to run a duty. -/
  role : Duty → Role
  /-- The duties of a tick at each time, in order. -/
  duties : Time → List Duty
  /-- The duties that follow a delivery, in order. -/
  deliverDuties : Time → List Duty := fun _ => []
  /-- The first state, from the node's own key and its proofs of membership. -/
  init : Fin pub.n → Membership pub.n Role Body → State
  /-- The start of a tick, with every transaction the node has received so far. -/
  clock : State → Time → List Tx → State
  /-- Run a duty: the new state, and messages to sign, each with its role and the objects it
  carries. -/
  act : State → Duty → State × List (Role × Msg Item Body × List (Obj pub.n Role Item Body))
  /-- Messages to send unsigned, after the duties. Relaying is carrying a received object. -/
  gossip : State → Time → List (Msg Item Body × List (Obj pub.n Role Item Body))
  /-- Receive any object, with the digests of the items in it. -/
  process : State → Obj pub.n Role Item Body → List (Item × Nat) → State
  /-- Note an object this node has just sent. -/
  recordOwn : State → Obj pub.n Role Item Body → List (Item × Nat) → State
  /-- Wake up at the given time. What the new state does not copy is lost. -/
  restart : Fin pub.n → State → Time → State
  /-- The ledgers users read. -/
  out : Out → State → Ledger
  /-- The slashing rule: these two objects convict whoever signed both. -/
  conflicts : Obj pub.n Role Item Body → Obj pub.n Role Item Body → Bool
  /-- Messages the network may deliver late. They are owed only in the healthy regime, and there
  only within the longer delay the protocol advertises (`Params.slowDelay`). -/
  slow : Obj pub.n Role Item Body → Prop := fun _ => False

attribute [instance] Protocol.decRole Protocol.decItem Protocol.decBody Protocol.cntItem

/-- The objects a protocol sends. -/
abbrev Protocol.Object {pub : Public} {Out : Type} (P : Protocol pub Out) : Type :=
  Obj pub.n P.Role P.Item P.Body

/-- A protocol for every number of validators and every delay. -/
abbrev ProtocolFamily (O : OutputSchema) := (pub : Public) → Protocol pub O.Id

end Slim

end
