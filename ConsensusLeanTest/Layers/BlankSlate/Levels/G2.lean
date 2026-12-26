module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Rules

@[expose] public section

/-! # G2. Voting with locks at node level

One level more detailed than `Voting/Rules`: a node has a state and the rules say how the state
changes, where the paper level says what a node "finds" and "holds". A node keeps the votes of the
slot it is closing with the delay at which each arrived, the results of the last `span` slots, and a
list of locks, each a block with the slot after which it was written. Older results and expired
locks are dropped. The network says after how many delays each vote reaches each node.

The level is written for any counting, and for a lock that rests on `span` results and binds for
`life` slots, so the same text serves every such protocol. `run` reads a run of the paper level off
an execution; the link to the paper level is that this run follows the paper rules (`Refines`).

Left out: the node's clock within a slot (the state is given at the moment the node closes each
slot), how messages are relayed, and restarts. Closing a slot and choosing a head are relations, not
functions: both pick a highest block. -/

namespace Consensus.Slate.G2

open Consensus.Slate.Voting Consensus.Slate.Carry

variable {V B : Type}

/-- A vote that a node holds: who cast it, for which block, and how many delays after the start of
its slot it arrived. -/
structure Held (V B : Type) where
  voter : V
  block : B
  delay : Nat

/-- **The state of a node** when it closes a slot, 6 delays after the slot's start. -/
structure Node (V B : Type) where
  /-- The votes of the slot. -/
  votes : List (Held V B)
  /-- The results that it kept: slot and block, newest first. -/
  results : List (Nat × B)
  /-- Its locks: a block, and the slot after which the lock was written. -/
  locks : List (B × Nat)

/-- The votes that arrived within `d` delays. -/
def within (l : List (Held V B)) (d : Nat) : Votes V B :=
  {x | ∃ h ∈ l, h.delay ≤ d ∧ x = (h.voter, h.block)}

variable [PartialOrder B]

/-- The node holds a lock on `X` that binds in slot `s`: `X` is below a stored lock that is old
enough to be known and has not expired. -/
def Node.Locked (life : Nat) (n : Node V B) (s : Nat) (X : B) : Prop :=
  ∃ e ∈ n.locks, X ≤ e.1 ∧ e.2 + 2 ≤ s ∧ s ≤ e.2 + life

/-- `R` is the result of the slot: the highest block with a majority, or none. -/
def Node.Finds (c : Counting V B) (n : Node V B) (s : Nat) : Option B → Prop
  | some R => c.Majority s (within n.votes 2) (within n.votes 6) R ∧
      ∀ C, c.Majority s (within n.votes 2) (within n.votes 6) C → C ≤ R
  | none => ∀ C, ¬ c.Majority s (within n.votes 2) (within n.votes 6) C

/-- **Closing slot `s`**: from the state `old` in which the node closed slot `s - 1` to the state
`new`. It keeps the result of `s` and the `span - 1` results before it. It drops the locks that
bind no slot after `s + 1`. And if it now has `span` results in a row, it writes a lock on the
highest block below all of them. -/
structure Closes (c : Counting V B) (span life s : Nat) (old new : Node V B) : Prop where
  result : ∃ R, new.Finds c s R ∧
    new.results = ((R.map fun R => (s, R)).toList ++ old.results).take span
  kept : ∀ e, e.2 < s → (e ∈ new.locks ↔ e ∈ old.locks ∧ s + 2 ≤ e.2 + life)
  written : ∀ X, (X, s) ∈ new.locks ↔
    (∀ i, s < i + span → i ≤ s → ∃ R, (i, R) ∈ new.results ∧ X ≤ R) ∧ span ≤ s + 1 ∧
      ∀ Y, (∀ i, s < i + span → i ≤ s → ∃ R, (i, R) ∈ new.results ∧ Y ≤ R) → Y ≤ X
  none_later : ∀ e ∈ new.locks, e.2 ≤ s

/-- **An execution.** -/
structure Exec (V B : Type) where
  voters : Nat → Set V
  others : Nat → Set V
  awake : Nat → Set V
  /-- The vote that a voter sends. -/
  vote : Nat → V → B
  /-- The proposals that the honest proposers of a slot send, and those that a node receives. -/
  leaders : Nat → Set (V × Proposal V B)
  received : Nat → V → Set (Proposal V B)
  /-- **The network**: the vote of `x` for `X` in slot `s` reaches `v` after this many delays from
  the start of the slot, or never. -/
  reaches : V → Nat → V → B → Option Nat
  /-- The state in which each node closes each slot. -/
  node : V → Nat → Node V B

namespace Exec

variable (e : Exec V B) (life : Nat)

/-- **The paper-level run of an execution.** What a node has seen, found and holds is read off its
state. -/
def run : Run V B where
  voters := e.voters
  others := e.others
  awake := e.awake
  vote := e.vote
  seen v s d := within (e.node v s).votes d
  received := e.received
  leaders := e.leaders
  result v s := ((e.node v s).results.find? fun x => x.1 = s).map Prod.snd
  locked v s X := ∃ t, t + 1 = s ∧ (e.node v t).Locked life s X

variable [OrderBot B] (c : Counting V B) (p : Proposing V B) (span : Nat)

/-- **The rules of an execution.** -/
structure Valid : Prop where
  tree : ∀ a b d : B, a ≤ d → b ≤ d → OneChain a b
  /-- A node that is awake holds exactly the votes that reached it within 6 delays. -/
  holds : ∀ s, ∀ v ∈ e.awake s, ∀ h, h ∈ (e.node v s).votes ↔
    e.reaches v s h.voter h.block = some h.delay ∧ h.delay ≤ 6
  /-- Only members vote, and what reaches a node from a voter is its vote. -/
  genuine : ∀ v s x X d, e.reaches v s x X = some d →
    (x ∈ e.voters s ∨ x ∈ e.others s) ∧ (x ∈ e.voters s → X = e.vote s x)
  /-- A node starts with nothing, and closes every slot in which it is awake. -/
  first : ∀ v, (e.node v 0).locks = [] ∧ (e.node v 0).results.length ≤ 1
  closes : ∀ s, ∀ v ∈ e.awake (s + 1), Closes c span life (s + 1) (e.node v s) (e.node v (s + 1))
  /-- A node that slept keeps no result of the slot and writes no lock. -/
  asleep : ∀ s, ∀ v ∉ e.awake s, (∀ R, (s, R) ∉ (e.node v s).results) ∧
    ∀ X, (X, s) ∉ (e.node v s).locks
  joined : ∀ s, e.voters (s + 1) ⊆ e.awake s
  start : ∀ v ∈ e.voters 0, e.vote 0 v = ⊥
  onParent : ∀ s v, ∀ P ∈ e.received s v, P.parent < P.block
  /-- Voting and proposing, by the rules of the paper level, on the node's own state. -/
  votes : ∀ s, ∀ v ∈ e.voters (s + 1),
    ∃ H, (e.run life).Head c v s (p.view (e.run life) v s) H ∧ p.casts (e.run life) s v H
  proposes : ∀ s q P, (q, P) ∈ e.leaders (s + 1) → q ∈ e.awake s ∧
    P.votes = within (e.node q s).votes 4 ∧ (e.run life).Head c q s P.votes P.parent
  proposers : p.allowed (e.run life)

end Exec

/-- **The link to the paper level**: the run of an execution that follows the rules of this level
follows the paper rules of the protocol with the lock kind `K`. -/
def Refines [OrderBot B] (c : Counting V B) (K : LockKind V B) (p : Proposing V B)
    (span life : Nat) : Prop :=
  ∀ e : Exec V B, e.Valid life c p span → (e.run life).Follows c [K] p

end Consensus.Slate.G2

end
