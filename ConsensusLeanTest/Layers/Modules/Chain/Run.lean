module
public import ConsensusLeanTest.Layers.Modules.Generic.Claims
public import Mathlib.Data.Set.Card
public import Mathlib.Order.BoundedOrder.Basic

@[expose] public section

/-! # Chains with votes and locks

A family of protocols. In every slot some validators vote for a block. A node takes the highest
block with a majority as the *result* of the slot, writes *locks* on some blocks, and votes in the
next slots for blocks that extend its locks. A member of the family says how validators are counted,
how results and heads are read off votes, and which locks are written (`Design`).

`B` is the type of blocks, `⊥` is genesis, and `a ≤ b` means that `b` extends `a`. Time in a slot is
counted in message delays: votes are cast 1 delay after its start, and a slot lasts 4. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## Counting votes -/

/-- A set of votes, each a validator and the block that it voted for. -/
abbrev Votes (V B : Type) := Set (V × B)

/-- The validators heard from. -/
def heard (all : Votes V B) : Set V := {v | ∃ X, (v, X) ∈ all}

/-- The validators that support `C`: heard voting once only, in time, for an extension of `C`. -/
def support (early all : Votes V B) (C : B) : Set V :=
  {v | (∃ X, (v, X) ∈ early ∧ C ≤ X) ∧ ∀ X Y, (v, X) ∈ all → (v, Y) ∈ all → X = Y}

/-- More than half of the validators heard from support `C`. `size` says how much a set of
validators counts. -/
def Majority (size : Set V → Nat) (early all : Votes V B) (C : B) : Prop :=
  size (heard all) < 2 * size (support early all C)

/-! ## A run -/

/-- What happens. -/
structure Run (V B : Type) where
  /-- The committee members of the slot that vote as the protocol says. -/
  voters : Nat → Set V
  /-- The other members that may vote: the faulty ones, and in an outage also honest ones that
  slept too long to hold the locks. -/
  others : Nat → Set V
  /-- The honest nodes awake from the start of the slot until it is confirmed. -/
  awake : Nat → Set V
  /-- The vote of a voter. -/
  vote : Nat → V → B
  /-- `seen v s d`: the votes of slot `s` that node `v` has `d` delays after the slot's start. -/
  seen : V → Nat → Nat → Votes V B
  /-- The votes of the slot before that a node takes over from proposals. -/
  listed : Nat → V → Votes V B
  /-- The block on which a node would build in a slot. -/
  head : Nat → V → B
  /-- What a node finds in the votes of a slot, 6 delays after the slot's start. -/
  result : V → Nat → Option B
  /-- `locks v j s`: the blocks on which the locks that `v` wrote after slot `j` hold it in slot
  `s`. -/
  locks : V → Nat → Nat → Set B

/-- A rule for locks: on which blocks the locks that `v` wrote after slot `j` hold it in slot
`s`. -/
abbrev LockRule (V B : Type) := Run V B → V → Nat → Nat → Set B

/-- **A member of the family.** -/
structure Design (V B : Type) where
  /-- How much a set of validators counts in a slot. -/
  size : Nat → Set V → Nat
  /-- `result r v s R`: node `v` may take `R` as its result of slot `s`. -/
  result : Run V B → V → Nat → Option B → Prop
  /-- The locks of the nodes. -/
  locks : LockRule V B
  /-- `head r v s votes H`: given these votes of slot `s`, node `v` may build on `H` in slot
  `s + 1`. -/
  head : Run V B → V → Nat → Votes V B → B → Prop

namespace Run

variable (r : Run V B)

/-- In slot `s`, node `v` is locked on `X`. The result of a slot `j` is known only in the middle of
slot `j + 1`, so its locks bind votes from slot `j + 2` on. -/
def Locked (v : V) (s : Nat) (X : B) : Prop :=
  ∃ j, j + 2 ≤ s ∧ X ∈ r.locks v j s

/-- The results of node `v` in the `k` slots up to `j` all extend `X`. -/
def Rests (k : Nat) (v : V) (j : Nat) (X : B) : Prop :=
  k ≤ j + 1 ∧ ∀ i, j < i + k → i ≤ j → ∃ R, r.result v i = some R ∧ X ≤ R

/-- **The simple result** of a slot is the highest block with a majority, if there is one. Support
must have come within 2 delays, and all votes heard within 6 count. -/
def Result (size : Nat → Set V → Nat) (v : V) (s : Nat) (result : Option B) : Prop := ∀ C,
  Majority (size s) (r.seen v s 2) (r.seen v s 6) C ↔ ∃ R, result = some R ∧ C ≤ R

/-- **The simple head** of node `v` in slot `s + 1`, given votes of slot `s`: the highest block that
is a lock of `v`, or has a majority and is on one chain with all locks of `v`. -/
structure Head (size : Nat → Set V → Nat) (v : V) (s : Nat) (votes : Votes V B) (H : B) :
    Prop where
  aboveLocks : ∀ X, r.Locked v (s + 1) X → X ≤ H
  aboveMajorities : ∀ C, Majority (size s) votes votes C →
    (∀ X, r.Locked v (s + 1) X → OneChain C X) → C ≤ H
  isOne : H = ⊥ ∨ r.Locked v (s + 1) H ∨ Majority (size s) votes votes H

end Run

/-- The designs with the simple result and head. -/
def Design.simple (size : Nat → Set V → Nat) (locks : LockRule V B) : Design V B where
  size
  result r := r.Result size
  locks
  head r := r.Head size

/-- Among them, those in which every validator counts once. -/
noncomputable def Design.plain (locks : LockRule V B) : Design V B :=
  .simple (fun _ => Set.ncard) locks

namespace Run

variable (r : Run V B) (D : Design V B)

/-- The votes of slot `s` that `v` uses to vote in slot `s + 1`: those it had after 3 delays, and
those listed in proposals that it has by now. -/
def view (v : V) (s : Nat) : Votes V B := r.seen v s 3 ∪ (r.seen v s 5 ∩ r.listed (s + 1) v)

/-- **The rules of the chain.** They hold in every slot, whatever the network does. -/
structure Follows : Prop where
  /-- Two blocks below one block are on one chain. -/
  tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b
  /-- All vote for genesis in slot 0. -/
  start : ∀ v ∈ r.voters 0, r.vote 0 v = ⊥
  /-- Only members vote, and a voter votes once. -/
  genuine : ∀ v s d x X, (x, X) ∈ r.seen v s d →
    (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)
  /-- An awake node forgets no vote. -/
  keeps : ∀ s, ∀ v ∈ r.awake s, ∀ d d', d ≤ d' → r.seen v s d ⊆ r.seen v s d'
  /-- Who votes in a slot was awake in the one before. -/
  joined : ∀ s, r.voters (s + 1) ⊆ r.awake s
  /-- **Results** are those of the design. -/
  results : ∀ s, ∀ v ∈ r.awake s, D.result r v s (r.result v s)
  /-- A node that slept has no result. -/
  asleep : ∀ s, ∀ v ∉ r.awake s, r.result v s = none
  /-- **Locks** are those of the design. -/
  writes : ∀ v j, r.locks v j = D.locks r v j
  /-- **Voting**: for the head, or for a block above it. -/
  heads : ∀ s, ∀ v ∈ r.voters (s + 1), D.head r v s (r.view v s) (r.head (s + 1) v)
  votes : ∀ s, ∀ v ∈ r.voters (s + 1), r.head (s + 1) v ≤ r.vote (s + 1) v

/-- **The output.** Node `v` confirms `C` in slot `s` if its result extends `C`, and `C` is on one
chain with its locks. So a node outputs nothing against a lock, but it keeps the result. -/
def Confirms (v : V) (s : Nat) (C : B) : Prop :=
  (∃ R, r.result v s = some R ∧ C ≤ R) ∧ ∀ X, r.Locked v (s + 1) X → OneChain C X

/-- All voters of slot `s` vote for extensions of `C`. The `others` may vote for anything. -/
def AllVoteFor (s : Nat) (C : B) : Prop := ∀ v ∈ r.voters s, C ≤ r.vote s v

/-- **A good slot**: the network delivers votes within one delay until the slot is confirmed, and
voters outnumber the others. About the other slots nothing is assumed, neither about messages nor
about how many vote. -/
structure Good (s : Nat) : Prop where
  /-- Votes cast 1 delay after the start have arrived after 2. -/
  arrive : ∀ x ∈ r.voters s, ∀ v ∈ r.awake s, (x, r.vote s x) ∈ r.seen v s 2
  /-- What one awake node has, all have a delay later. -/
  relay : ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, ∀ d, 2 ≤ d → d ≤ 5 → r.seen v s d ⊆ r.seen w s (d + 1)
  /-- The voters outnumber the others. -/
  majority : D.size s (r.others s) < D.size s (r.voters s)

/-- **An outage** in the slots strictly between `m` and `e`, with `e ≤ m + l`. All other slots are
good. Whoever counts as a voter from slot `m + 1` to slot `e` was awake in the slots `m - k` to `m`.
Other honest members that vote then count among `others`. -/
structure Outage (k l m e : Nat) : Prop where
  before : ∀ i ≤ m, r.Good D i
  after : ∀ i, e ≤ i → r.Good D i
  short : m < e ∧ e ≤ m + l
  stayed : ∀ s, m < s → s ≤ e → ∀ v ∈ r.voters s, ∀ i, m ≤ i + k → i ≤ m → v ∈ r.awake i

end Run

end Consensus.Layers.Modules
end
