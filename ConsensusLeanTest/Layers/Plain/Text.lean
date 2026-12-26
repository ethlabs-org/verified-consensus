module
public import ConsensusLeanTest.Layers.Chain.Claims
public import ConsensusLeanTest.Layers.Chain.LockRule

@[expose] public section

/-! # An available chain with votes and locks, in short

This is the text of the simple levels: `Paper`, `ShortLocks`, `FastLocks`, `Weights` and
`TwoProposers`. It is proved to be a special case of the core `Chain.Run` that all other levels
share (`Plain.SpecialCase` in `Plain/Core`). So a reader of these levels need not read the core.

A slot has a proposer and a committee. The members vote for the head of the chain, and a node
confirms a block once more than half of the votes of a slot support it. Locks are blocks that bind a
node's vote, so that it stays on the confirmed chain when messages are lost.

`B` is the type of blocks, `⊥` is genesis, and `a ≤ b` means that `b` extends `a`. Time inside a
slot is counted in message delays: votes are cast 1 delay after its start, and a slot lasts 4. Slot
`s` is counted 6 delays after its start, which is in slot `s + 1`. Messages can be late or lost,
and nodes sleep and wake up.

Kept simple here: every node has every block, nobody votes early, a node is awake for a whole slot
or not at all, and locks stay where they are. -/

namespace Consensus.Layers.Plain

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- The parts of a level. -/
structure Parts (V B : Type) where
  /-- How much a set of validators counts in a slot. -/
  size : Nat → Set V → Nat
  /-- Which locks a node writes after a slot. -/
  writes : LockRule V B
  /-- What nodes do with proposals. -/
  ballot : Ballot V B

/-- What happens. -/
structure Run (V B : Type) where
  /-- The committee members of the slot that vote as the protocol says. -/
  voters : Nat → Set V
  /-- The other members that may vote: the faulty ones, and in an outage also honest ones that
  slept too long to hold the locks. -/
  others : Nat → Set V
  /-- The honest nodes awake from the start of the slot until they have counted it. -/
  awake : Nat → Set V
  /-- The vote of a voter. -/
  vote : Nat → V → B
  /-- `seen v s d`: the votes of slot `s` that node `v` has `d` delays after the slot's start. -/
  seen : V → Nat → Nat → Votes V B
  /-- What a node finds in the votes of a slot, if anything. -/
  result : V → Nat → Option B
  /-- The proposals that a node has received 1 delay after the start of the slot. -/
  received : Nat → V → Set (Proposal V B)
  /-- The slot's honest and awake proposers, with their proposals. -/
  leaders : Nat → Set (V × Proposal V B)

namespace Run

variable (r : Run V B) (P : Parts V B)

/-- **The votes of slot `s` that `v` uses to vote in slot `s + 1`**: those that it had after 3
delays, and those listed in proposals, if it has the vote by now or has seen two other votes of the
same sender. -/
def view (v : V) (s : Nat) : Votes V B := r.seen v s 3 ∪
  {x | (∃ Q ∈ P.ballot.takes (s + 1) v (r.received (s + 1) v), x ∈ Q.votes.all) ∧
    (x ∈ r.seen v s 5 ∨ x.1 ∈ votedTwice (r.seen v s 5))}

/-- What a node writes down about a slot. -/
def notes (v : V) (s : Nat) : Note V B := ⟨r.seen v s 2, r.seen v s 6, r.result v s⟩

/-- **The locks of node `v`** when it votes in slot `s + 1`. After each slot it writes new ones, and
it drops those that bind no later vote. -/
def held (v : V) : Nat → Set (Lock B)
  | 0 => ∅
  | s + 1 => {L ∈ held v s ∪ P.writes s (fun i _ => r.notes v i) (held v s) | s + 2 ≤ L.last}

/-- A head of node `v` in slot `s + 1`, given votes `S` of slot `s`. -/
def Head (v : V) (s : Nat) (S : Votes V B) (H : B) : Prop :=
  IsHead P.size (Lock.block '' r.held P v s) s (full S 0) H

/-- **A slot on time**: votes cast 1 delay after its start have arrived after 2, and voters
outnumber the others. -/
structure OnTime (s : Nat) : Prop where
  arrive : ∀ x ∈ r.voters s, ∀ v ∈ r.awake s, (x, r.vote s x) ∈ r.seen v s 2
  majority : P.size s (r.others s) < P.size s (r.voters s)

/-- **A good slot**: it is on time, and the network goes on to deliver within one delay until the
slot is counted. About other slots nothing is assumed. -/
structure Good (s : Nat) : Prop extends r.OnTime P s where
  /-- The votes that one awake node has, all have a delay later, or two others of the same
  sender. -/
  relay : ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, ∀ d, 2 ≤ d → d ≤ 5 →
    Backed (r.seen v s d) (r.seen w s (d + 1))
  /-- The next slot's honest proposals arrive. -/
  proposal : ∀ x ∈ r.leaders (s + 1), ∀ v ∈ r.awake s, x.2 ∈ r.received (s + 1) v

/-- **The rules of the protocol.** They hold in every slot, whatever the network does. -/
structure Follows : Prop where
  tree : Tree B
  /-- All vote for genesis in slot 0. -/
  start : ∀ v ∈ r.voters 0, r.vote 0 v = ⊥
  /-- Only members vote, and a voter votes once. -/
  genuine : ∀ v s d x X, (x, X) ∈ r.seen v s d →
    (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)
  /-- An awake node forgets no vote of a slot until it has counted it. -/
  keeps : ∀ s, ∀ v ∈ r.awake s, ∀ d d', d ≤ d' → d' ≤ 6 → r.seen v s d ⊆ r.seen v s d'
  /-- Who votes in a slot was awake in the one before. -/
  joined : ∀ s, r.voters (s + 1) ⊆ r.awake s
  /-- **The result** of a slot is the highest block with a majority, if there is one. Support must
  have come within 2 delays, and all votes heard within 6 count. -/
  results : ∀ s, ∀ v ∈ r.awake s, ∀ C, Majority P.size s (r.seen v s 2) (r.seen v s 6) C ↔
    ∃ R, r.result v s = some R ∧ C ≤ R
  asleep : ∀ s, ∀ v ∉ r.awake s, r.result v s = none
  /-- A proposal is a new block on its parent. All votes that it lists count. -/
  onParent : ∀ s v, ∀ Q ∈ r.received s v, Q.parent < Q.block ∧ Q.votes.resolved = Q.votes.all
  /-- **Voting**: from the head, as the ballot says. -/
  votes : ∀ s, ∀ v ∈ r.voters (s + 1), ∃ H, r.Head P v s (r.view P v s) H ∧
    P.ballot.picks (s + 1) v (r.received (s + 1) v) H (r.vote (s + 1) v)
  /-- **Proposing**: an honest proposer builds on its head, and lists the votes that it has. -/
  proposes : ∀ s p Q, (p, Q) ∈ r.leaders (s + 1) → p ∈ r.awake s ∧ Q.parent < Q.block ∧
    Q.votes = full (r.seen p s 4) (4 * s + 4) ∧
      ∃ H, r.Head P p s (r.seen p s 4) H ∧ P.ballot.builds (s + 1) p H Q.parent

/-- **Confirming.** Node `v` confirms `C` in slot `s` if its result extends `C`, and `C` is on one
chain with its locks. -/
def Confirms (v : V) (s : Nat) (C : B) : Prop :=
  (∃ R, r.result v s = some R ∧ C ≤ R) ∧ ∀ L ∈ r.held P v s, OneChain C L.block

/-- The outcome, about which the claims are made. -/
def outcome : Outcome V B where
  good := r.Good P
  onTime := r.OnTime P
  awake := r.awake
  voters := r.voters
  vote := r.vote
  confirms := r.Confirms P
  onlyLeader s p Q := r.leaders (s + 1) = {(p, Q)} ∧ ∀ v ∈ r.awake s, r.received (s + 1) v ⊆ {Q}
  hasHead v s := ∀ S, ∃ H, r.Head P v s S H

end Run

end Consensus.Layers.Plain
end
