module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Rules

@[expose] public section

/-! # S2. Voting with locks, with nodes that remember, sleep and restart

A level between the paper level and the node level. The paper level says what a node "finds" and
"holds" by looking at the whole past of the run. Here a node has a memory, and the rules say how it
changes from slot to slot: the results of the last `span` slots, and a list of locks, each a block
with the last slot in which it binds. A node that restarts loses its results and keeps its locks,
and takes part again from the first full slot after the restart. A node that only sleeps keeps its
memory. There are no messages and no clocks: what a node has seen of the votes is as at the paper
level.

The level is written for any counting and proposing, and for a lock that rests on `span` results
and binds for `life` slots. The link to the paper level is that the run of an execution follows the
paper rules (`Refines`). Closing a slot is a relation, not a function: it picks highest blocks. -/

namespace Consensus.Slate.S2

open Consensus.Slate.Voting Consensus.Slate.Carry

variable {V B : Type}

/-- **What a node remembers** between slots. -/
structure Memory (B : Type) where
  /-- The results that it kept: slot and block, newest first. -/
  results : List (Nat × B)
  /-- Its locks: a block, and the last slot in which the lock binds. -/
  locks : List (B × Nat)

/-- `R` is the result in these votes: the highest block with a majority, or none. -/
def Finds [LE B] (c : Counting V B) (s : Nat) (early all : Votes V B) : Option B → Prop
  | some R => c.Majority s early all R ∧ ∀ C, c.Majority s early all C → C ≤ R
  | none => ∀ C, ¬ c.Majority s early all C

variable [PartialOrder B]

/-- In slot `s`, the memory holds a lock on `X`: `X` is below a stored lock that still binds. -/
def Memory.Locked (m : Memory B) (s : Nat) (X : B) : Prop := ∃ e ∈ m.locks, X ≤ e.1 ∧ s ≤ e.2

/-- The memory has `span` results in a row up to slot `s`, and all of them extend `X`. -/
def Memory.Rests (m : Memory B) (span s : Nat) (X : B) : Prop :=
  span ≤ s + 1 ∧ ∀ i, s < i + span → i ≤ s → ∃ R, (i, R) ∈ m.results ∧ X ≤ R

/-- **Closing slot `s`**, for a node that was awake in it, from the memory `old` to the memory
`new`, given the votes that it had after 2 and after 6 delays. It keeps the result of `s` and the
`span - 1` kept results before it. It drops the locks that bind no vote from slot `s + 2` on. And
if it now has `span` results in a row, it writes a lock on the highest block below all of them,
with last slot `s + life`. -/
structure Closes (c : Counting V B) (span life s : Nat) (early all : Votes V B)
    (old new : Memory B) : Prop where
  result : ∃ R, Finds c s early all R ∧
    new.results = ((R.map fun R => (s, R)).toList ++ old.results).take span
  locks : ∀ e, e ∈ new.locks ↔ (e ∈ old.locks ∧ s + 2 ≤ e.2) ∨
    (e.2 = s + life ∧ new.Rests span s e.1 ∧ ∀ Y, new.Rests span s Y → Y ≤ e.1)

/-- **An execution**: a run of the paper level, the memory with which each node leaves each slot,
and the nodes that restart in each slot. -/
structure Exec (V B : Type) where
  run : Run V B
  memory : V → Nat → Memory B
  restarts : Nat → Set V

namespace Exec

variable (e : Exec V B)

/-- The memory with which a node enters a slot. At the start it is empty. -/
def before (v : V) : Nat → Memory B
  | 0 => ⟨[], []⟩
  | s + 1 => e.memory v s

variable [OrderBot B] (c : Counting V B) (p : Proposing V B) (span life : Nat)

/-- **The rules of an execution.** -/
structure Valid : Prop where
  /-- The rules of the paper level that do not say what a result or a lock is. -/
  frame : e.run.Frame c p
  /-- Every block has finitely many ancestors, and a lock rests on at least one result. -/
  finite : ∀ X : B, {Y | Y ≤ X}.Finite
  rests : 1 ≤ span
  /-- **Awake**: the node closes the slot. -/
  closes : ∀ s, ∀ v ∈ e.run.awake s,
    Closes c span life s (e.run.seen v s 2) (e.run.seen v s 6) (e.before v s) (e.memory v s)
  /-- **Restart**: the node is not awake in the slot, loses its results and keeps its locks. -/
  restart : ∀ s, ∀ v ∈ e.restarts s, v ∉ e.run.awake s ∧ (e.memory v s).results = [] ∧
    (e.memory v s).locks = (e.before v s).locks
  /-- **Asleep** without a restart: the node keeps its memory. -/
  asleep : ∀ s, ∀ v ∉ e.run.awake s, v ∉ e.restarts s → e.memory v s = e.before v s
  /-- What a node finds in a slot is the result of that slot in its memory. -/
  finds : ∀ v s, e.run.result v s = ((e.memory v s).results.find? fun x => x.1 = s).map Prod.snd
  /-- What a node holds when it votes in slot `s` is in the memory with which it left slot `s - 2`:
  it closes slot `s - 1` only after that vote. -/
  holds : ∀ v s X, e.run.locked v s X ↔ ∃ t, t + 2 = s ∧ (e.memory v t).Locked s X

end Exec

/-- **The link to the paper level**: the run of an execution that follows the rules of this level
follows the paper rules of the protocol with the lock kind `K`. -/
def Refines [OrderBot B] (c : Counting V B) (K : LockKind V B) (p : Proposing V B)
    (span life : Nat) : Prop :=
  ∀ e : Exec V B, e.Valid c p span life → e.run.Follows c [K] p

end Consensus.Slate.S2

end
