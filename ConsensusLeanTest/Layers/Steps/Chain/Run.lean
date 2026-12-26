module
public import ConsensusLeanTest.Layers.Steps.Chain.Claims
public import Mathlib.Data.Set.Finite.Basic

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

/-! ## What a level fills in -/

/-- What a node makes of the votes of a slot. -/
structure Count (V B : Type) where
  /-- How much a set of validators counts in a slot. -/
  size : Nat → Set V → Nat
  /-- The blocks that a node finds confirmed. Its result is the highest of them. -/
  finds : V → Nat → (early all : Votes V B) → Set B
  /-- The heads that a node with these locks may choose. -/
  heads : V → Nat → (locks : Set B) → Votes V B → Set B

/-- The three parts of a level. -/
structure Parts (V B : Type) extends Count V B where
  /-- The locks: the blocks that bind a node's vote in a slot, given all that it wrote down. -/
  locks : V → (Nat → Note V B) → Nat → Set B
  ballot : Ballot V B

/-- **Counting by majority**: confirmed is what more than half support, and the head is the highest
such block that fits the locks. -/
def byMajority (size : Nat → Set V → Nat) : Count V B :=
  ⟨size, fun _ s early all => {C | Majority size s early all C},
    fun _ s locks votes => {H | IsHead size locks s votes H}⟩

/-- A level that counts by majority, with one rule for the locks of all nodes. -/
abbrev simple (size : Nat → Set V → Nat) (locks : (Nat → Note V B) → Nat → Set B)
    (ballot : Ballot V B) : Parts V B := ⟨byMajority size, fun _ => locks, ballot⟩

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

variable (r : Run V B)

/-- The votes of slot `s` that `v` uses to vote in slot `s + 1`: those it had after 3 delays, and
those that it takes from a proposal and has by now. -/
def view (b : Ballot V B) (v : V) (s : Nat) : Votes V B :=
  r.seen v s 3 ∪ (r.seen v s 5 ∩ b.takes (s + 1) v (r.received (s + 1) v))

/-- What a node wrote down about each slot. A node that slept used no votes. -/
def notes (b : Ballot V B) (v : V) (s : Nat) : Note V B :=
  ⟨r.seen v s 2, r.seen v s 6, r.result v s, {x | v ∈ r.awake s ∧ x ∈ r.view b v s}⟩

/-- The same, if the node uses these `votes` of slot `s`. A proposer does, for its own proposal. -/
def notesFor (b : Ballot V B) (v : V) (s : Nat) (votes : Votes V B) (i : Nat) : Note V B :=
  { r.notes b v i with used := if i = s then votes else (r.notes b v i).used }

/-- **The rules of the protocol**, for given counting, locks and ballot. They hold in every slot,
whatever the network does. `binds v s votes` are the blocks that bind node `v` in slot `s + 1` when
it uses these `votes` of slot `s`. -/
structure Rules (c : Count V B) (b : Ballot V B) (binds : V → Nat → Votes V B → Set B) : Prop where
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
  /-- **The result** of a slot is the highest block that the votes confirm, if there is one.
  Support must have come within 2 delays, and all votes heard within 6 count. -/
  results : ∀ s, ∀ v ∈ r.awake s, ∀ C,
    C ∈ c.finds v s (r.seen v s 2) (r.seen v s 6) ↔ ∃ R, r.result v s = some R ∧ C ≤ R
  /-- A node that slept has no result. -/
  asleep : ∀ s, ∀ v ∉ r.awake s, r.result v s = none
  /-- A proposal is a new block on its parent. -/
  onParent : ∀ s v, ∀ Q ∈ r.received s v, Q.parent < Q.block
  /-- **Voting**: from the head, as the ballot says. -/
  votes : ∀ s, ∀ v ∈ r.voters (s + 1), 
    ∃ H ∈ c.heads v s (binds v s (r.view b v s)) (r.view b v s),
      b.picks (s + 1) v (r.received (s + 1) v) H (r.vote (s + 1) v)
  /-- **Proposing**: an honest proposer builds on its head, and lists the votes it has seen. -/
  proposes : ∀ s p Q, (p, Q) ∈ r.leaders (s + 1) → p ∈ r.awake s ∧ Q.votes = r.seen p s 4 ∧
    ∃ H ∈ c.heads p s (binds p s Q.votes) Q.votes, b.builds (s + 1) p H Q.parent

/-- **A good slot**: the network delivers within one delay, from the votes of the slot until its
confirmation in the next slot, and voters outnumber the others. About the other slots nothing is
assumed, neither about messages nor about how many vote. -/
structure Good (size : Nat → Set V → Nat) (s : Nat) : Prop where
  /-- Votes cast 1 delay after the start have arrived after 2. -/
  arrive : ∀ x ∈ r.voters s, ∀ v ∈ r.awake s, (x, r.vote s x) ∈ r.seen v s 2
  /-- What one awake node has, all have a delay later. -/
  relay : ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, ∀ d, 2 ≤ d → d ≤ 5 → r.seen v s d ⊆ r.seen w s (d + 1)
  /-- The next slot's honest proposals arrive. -/
  proposal : ∀ x ∈ r.leaders (s + 1), ∀ v ∈ r.awake s, x.2 ∈ r.received (s + 1) v
  /-- The voters outnumber the others. -/
  majority : size s (r.others s) < size s (r.voters s)

variable (P : Parts V B)

/-- The blocks that bind the vote of `v` in slot `s`. -/
def locks (v : V) (s : Nat) : Set B := P.locks v (r.notes P.ballot v) s

/-- The rules, with locks computed from what a node wrote down. -/
abbrev Follows : Prop := r.Rules P.toCount P.ballot fun v s votes =>
  P.locks v (r.notesFor P.ballot v s votes) (s + 1)

/-- The head of node `v` in slot `s + 1`, given votes of slot `s`. -/
abbrev Head (v : V) (s : Nat) (votes : Votes V B) (H : B) : Prop :=
  H ∈ P.heads v s (P.locks v (r.notesFor P.ballot v s votes) (s + 1)) votes

/-- **The output.** Node `v` confirms `C` in slot `s` if its result extends `C`, and `C` is on one
chain with its locks. So a node outputs nothing against a lock, but it keeps the result. -/
def Confirms (v : V) (s : Nat) (C : B) : Prop :=
  (∃ R, r.result v s = some R ∧ C ≤ R) ∧ ∀ X ∈ r.locks P v (s + 1), OneChain C X

/-- Slot `s + 1` has one proposer only, `p`. It is honest and awake, and proposes `Q`. -/
def OnlyLeader (s : Nat) (p : V) (Q : Proposal V B) : Prop :=
  r.leaders (s + 1) = {(p, Q)} ∧ ∀ v ∈ r.awake s, r.received (s + 1) v ⊆ {Q}

/-- The outcome, about which the claims are made. -/
def outcome : Outcome V B :=
  ⟨r.Good P.size, r.awake, r.voters, r.vote, r.Confirms P, r.OnlyLeader⟩

/-- **The rules can be followed**: whatever votes a node has, it has a head. Every block has
finitely many ancestors. -/
def HasHeads : Prop :=
  (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → ∀ v s votes, ∃ H, r.Head P v s votes H

end Run

end Consensus.Layers.Steps.Chain
end
