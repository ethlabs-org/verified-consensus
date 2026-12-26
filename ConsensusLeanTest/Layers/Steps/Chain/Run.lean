module
public import ConsensusLean.Init
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.BoundedOrder.Basic

@[expose] public section

/-! # An available chain with votes and locks

A slot has a proposer and a committee. The members vote for the head of the chain, and a node
confirms a block once more than half of the votes of a slot support it. Locks are blocks that bind a
node's vote, so that it stays on the confirmed chain when messages are lost.

Three things are left open here, and named in `Parts`: how votes are counted, which blocks a node is
locked on, and what a node does with proposals. A level of the protocol fills them in.

`B` is the type of blocks, `⊥` is genesis, and `a ≤ b` means that `b` extends `a`. Time inside a
slot is counted in message delays: votes are cast 1 delay after its start, and a slot lasts 4. The
network is not ideal: messages can be late or lost, and nodes sleep and wake up. -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## Votes -/

/-- A set of votes, each a validator and the block that it voted for. -/
abbrev Votes (V B : Type) := Set (V × B)

/-- Two blocks are on one chain. -/
def OneChain (C D : B) : Prop := C ≤ D ∨ D ≤ C

/-- Two blocks below one block are on one chain. -/
def Tree (B : Type) [PartialOrder B] : Prop := ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b

/-- The validators heard from. -/
def heard (all : Votes V B) : Set V := {v | ∃ X, (v, X) ∈ all}

/-- The validators that support `C`: heard voting once only, in time, for an extension of `C`. -/
def support (early all : Votes V B) (C : B) : Set V :=
  {v | (∃ X, (v, X) ∈ early ∧ C ≤ X) ∧ ∀ X Y, (v, X) ∈ all → (v, Y) ∈ all → X = Y}

/-! ## What a level fills in -/

/-- What a node writes down about a slot, 6 delays after its start: the votes it had after 2 delays,
all votes it has heard, and the highest block that these confirm. -/
structure Note (V B : Type) where
  early : Votes V B
  all : Votes V B
  result : Option B

/-- What a proposer sends: its block, the block below it, and the votes of the slot before that it
has seen. -/
structure Proposal (V B : Type) where
  block : B
  parent : B
  votes : Votes V B

/-- What nodes do with proposals. The number is the slot, and `V` the node. -/
structure Ballot (V B : Type) where
  /-- The votes that the node takes from the proposals it received. -/
  takes : Nat → V → Set (Proposal V B) → Votes V B
  /-- An honest proposer with this head may build on this block. -/
  builds : Nat → V → (head : B) → (parent : B) → Prop
  /-- A voter that received these proposals and has this head may vote for this block. -/
  picks : Nat → V → Set (Proposal V B) → (head : B) → (vote : B) → Prop

/-- The three parts of a level. -/
structure Parts (V B : Type) where
  /-- How much a set of validators counts in a slot. -/
  size : Nat → Set V → Nat
  /-- The locks: the blocks that bind a node's vote in a slot, given all that it wrote down. -/
  locks : (Nat → Note V B) → Nat → Set B
  ballot : Ballot V B

/-- More than half of the validators heard from support `C`. -/
def Parts.Majority (P : Parts V B) (s : Nat) (early all : Votes V B) (C : B) : Prop :=
  P.size s (heard all) < 2 * P.size s (support early all C)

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
  /-- What a node finds in the votes of a slot, 6 delays after the slot's start. -/
  result : V → Nat → Option B
  /-- The proposals that a node has received in the slot. -/
  received : Nat → V → Set (Proposal V B)
  /-- The slot's honest and awake proposers, with their proposals. -/
  leaders : Nat → Set (V × Proposal V B)

namespace Run

variable (r : Run V B) (P : Parts V B)

/-- What a node wrote down about each slot. -/
def notes (v : V) (s : Nat) : Note V B := ⟨r.seen v s 2, r.seen v s 6, r.result v s⟩

/-- The blocks that bind the vote of `v` in slot `s`. -/
def locks (v : V) (s : Nat) : Set B := P.locks (r.notes v) s

/-- **The head** of node `v` in slot `s + 1`, given votes of slot `s`: the highest block that is a
lock of `v`, or has a majority and is on one chain with all locks of `v`. -/
structure Head (v : V) (s : Nat) (votes : Votes V B) (H : B) : Prop where
  aboveLocks : ∀ X ∈ r.locks P v (s + 1), X ≤ H
  aboveMajorities : ∀ C, P.Majority s votes votes C →
    (∀ X ∈ r.locks P v (s + 1), OneChain C X) → C ≤ H
  isOne : H = ⊥ ∨ H ∈ r.locks P v (s + 1) ∨ P.Majority s votes votes H

/-- The votes of slot `s` that `v` uses to vote in slot `s + 1`: those it had after 3 delays, and
those that it takes from a proposal and has by now. -/
def view (v : V) (s : Nat) : Votes V B :=
  r.seen v s 3 ∪ (r.seen v s 5 ∩ P.ballot.takes (s + 1) v (r.received (s + 1) v))

/-- **The rules of the protocol.** They hold in every slot, whatever the network does. -/
structure Follows : Prop where
  tree : Tree B
  /-- All vote for genesis in slot 0. -/
  start : ∀ v ∈ r.voters 0, r.vote 0 v = ⊥
  /-- Only members vote, and a voter votes once. -/
  genuine : ∀ v s d x X, (x, X) ∈ r.seen v s d →
    (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)
  /-- An awake node forgets no vote. -/
  keeps : ∀ s, ∀ v ∈ r.awake s, ∀ d d', d ≤ d' → r.seen v s d ⊆ r.seen v s d'
  /-- Who votes in a slot was awake in the one before. -/
  joined : ∀ s, r.voters (s + 1) ⊆ r.awake s
  /-- **The result** of a slot is the highest block with a majority, if there is one. Support must
  have come within 2 delays, and all votes heard within 6 count. -/
  results : ∀ s, ∀ v ∈ r.awake s, ∀ C,
    P.Majority s (r.seen v s 2) (r.seen v s 6) C ↔ ∃ R, r.result v s = some R ∧ C ≤ R
  /-- A node that slept has no result. -/
  asleep : ∀ s, ∀ v ∉ r.awake s, r.result v s = none
  /-- A proposal is a new block on its parent. -/
  onParent : ∀ s v, ∀ Q ∈ r.received s v, Q.parent < Q.block
  /-- **Voting**: from the head, as the ballot says. -/
  votes : ∀ s, ∀ v ∈ r.voters (s + 1), ∃ H, r.Head P v s (r.view P v s) H ∧
    P.ballot.picks (s + 1) v (r.received (s + 1) v) H (r.vote (s + 1) v)
  /-- **Proposing**: an honest proposer builds on its head, and lists the votes it has seen. -/
  proposes : ∀ s p Q, (p, Q) ∈ r.leaders (s + 1) → p ∈ r.awake s ∧ Q.votes = r.seen p s 4 ∧
    ∃ H, r.Head P p s Q.votes H ∧ P.ballot.builds (s + 1) p H Q.parent

/-- **A good slot**: the network delivers within one delay, from the votes of the slot until its
confirmation in the next slot, and voters outnumber the others. About the other slots nothing is
assumed, neither about messages nor about how many vote. -/
structure Good (s : Nat) : Prop where
  /-- Votes cast 1 delay after the start have arrived after 2. -/
  arrive : ∀ x ∈ r.voters s, ∀ v ∈ r.awake s, (x, r.vote s x) ∈ r.seen v s 2
  /-- What one awake node has, all have a delay later. -/
  relay : ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, ∀ d, 2 ≤ d → d ≤ 5 → r.seen v s d ⊆ r.seen w s (d + 1)
  /-- The next slot's honest proposals arrive. -/
  proposal : ∀ x ∈ r.leaders (s + 1), ∀ v ∈ r.awake s, x.2 ∈ r.received (s + 1) v
  /-- The voters outnumber the others. -/
  majority : P.size s (r.others s) < P.size s (r.voters s)

/-- **The output.** Node `v` confirms `C` in slot `s` if its result extends `C`, and `C` is on one
chain with its locks. So a node outputs nothing against a lock, but it keeps the result. -/
def Confirms (v : V) (s : Nat) (C : B) : Prop :=
  (∃ R, r.result v s = some R ∧ C ≤ R) ∧ ∀ X ∈ r.locks P v (s + 1), OneChain C X

/-- All voters of slot `s` vote for extensions of `C`. The `others` may vote for anything. -/
def AllVoteFor (s : Nat) (C : B) : Prop := ∀ v ∈ r.voters s, C ≤ r.vote s v

/-! ## The claims

They use two numbers. After `k` results in a row that extend a block, a node is locked on it, and
the lock binds until `life` slots after the last of these results. -/

/-- From slot `g` on all slots are good, and slot `s` is late enough: if the run did not start well
(`g > 0`), locks from before `g` need time to expire. -/
def Settled (life g s : Nat) : Prop :=
  (∀ i, g ≤ i → r.Good P i) ∧ g ≤ s ∧ (g = 0 ∨ g + 2 * life ≤ s + 2)

/-- **Safety from `g` on**: later voters vote for extensions of what a node confirms, every awake
node confirms it in all later slots, and any two confirmed blocks are on one chain. With `g = 0`
this is sleepy safety. With `g` the first good slot after an outage it is recovery. -/
def Safe (life g : Nat) : Prop := ∀ s v C, r.Settled P life g s → r.Confirms P v s C →
  (∀ s' > s, r.AllVoteFor s' C) ∧ (∀ s' > s, ∀ w ∈ r.awake s', r.Confirms P w s' C) ∧
    ∀ s' v' C', r.Settled P life g s' → r.Confirms P v' s' C' → OneChain C C'

/-- Slot `s + 1` has one proposer only, `p`. It is honest and awake, and proposes `Q`. -/
def OnlyLeader (s : Nat) (p : V) (Q : Proposal V B) : Prop :=
  r.leaders (s + 1) = {(p, Q)} ∧ ∀ v ∈ r.awake s, r.received (s + 1) v ⊆ {Q}

/-- **Progress from `g` on**: in a slot whose only proposer is honest and awake, every awake node
confirms its new block. How often that happens is not part of the model. -/
def Live (life g : Nat) : Prop := ∀ s p Q, r.Settled P life g s → r.OnlyLeader s p Q →
  ∀ v ∈ r.awake (s + 1), r.Confirms P v (s + 1) Q.block

/-- **An outage** in the slots strictly between `m` and `e`, fewer than `life` in number. All other
slots are good, and since `m` is, the proposal of slot `m + 1` still arrives. Whoever counts as a
voter from slot `m + 1` to slot `e` was awake in the slots `m - k` to `m`, and so holds the locks.
Other honest members that vote then count among `others`. -/
structure Outage (k life m e : Nat) : Prop where
  before : ∀ i ≤ m, r.Good P i
  after : ∀ i, e ≤ i → r.Good P i
  short : m < e ∧ e ≤ m + life
  stayed : ∀ s, m < s → s ≤ e → ∀ v ∈ r.voters s, ∀ i, m ≤ i + k → i ≤ m → v ∈ r.awake i

/-- **The output survives an outage.** Let a node confirm `C` at least `k + 1` slots before it. Then
later voters vote for extensions of `C`, also during the outage. From slot `e` on, every awake node
confirms `C` in every slot. And during the outage, a node that was awake before it confirms nothing
that conflicts with `C`. -/
def Survives (k life : Nat) : Prop :=
  ∀ m e v s C, r.Outage P k life m e → s + k + 1 ≤ m → r.Confirms P v s C →
    (∀ s' > s, r.AllVoteFor s' C) ∧ (∀ s' ≥ e, ∀ w ∈ r.awake s', r.Confirms P w s' C) ∧
      ∀ w, (∀ i, m ≤ i + k → i ≤ m → w ∈ r.awake i) → ∀ s', m < s' → s' < e →
        ∀ D, r.Confirms P w s' D → OneChain C D

/-- **The rules can be followed**: whatever votes a node has, it has a head. Every block has
finitely many ancestors. -/
def HasHeads : Prop :=
  (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → ∀ v s votes, ∃ H, r.Head P v s votes H

end Run

end Consensus.Layers.Steps.Chain
end
