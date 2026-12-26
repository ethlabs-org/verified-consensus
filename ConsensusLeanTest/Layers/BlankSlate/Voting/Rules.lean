module
public import ConsensusLeanTest.Layers.BlankSlate.Carry.System
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Voting with locks: the rules, with three parts left open

A family of protocols given by text. In every slot the validators of a committee vote for a block;
a node finds a result in the votes of a slot, is bound by its locks, and votes for the proposal if
it sits on its head. Three parts are parameters, and a protocol of the family names one choice for
each:

* `Counting`: when a block has a majority, and when one set of validators outnumbers another;
* a list of `LockKind`s: when a node writes a lock, and how long it binds;
* `Proposing`: which votes a voter uses, and how it treats the proposals it received.

The participants are ideal: a given committee and given proposers in every slot. The network is not:
messages can be late or lost for some slots, and nodes sleep and wake up. `B` are the blocks, `⊥` is
genesis, and `a ≤ b` means that `b` extends `a`. Time inside a slot is counted in message delays:
votes are cast 1 delay after its start, and a slot lasts 4. -/

namespace Consensus.Slate.Voting

open Consensus.Slate.Carry

variable {V B : Type}

/-- A set of votes, each a validator and the block that it voted for. -/
abbrev Votes (V B : Type) := Set (V × B)

/-- What a proposer sends: its block, the block below it, and the votes of the slot before that it
has seen. -/
structure Proposal (V B : Type) where
  block : B
  parent : B
  votes : Votes V B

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
  /-- The proposals that a node has received in the slot. -/
  received : Nat → V → Set (Proposal V B)
  /-- The proposers of the slot that are honest and awake, with their proposals. -/
  leaders : Nat → Set (V × Proposal V B)
  /-- What a node finds in the votes of a slot, 6 delays after the slot's start. -/
  result : V → Nat → Option B
  /-- The locks that a node holds in a slot. -/
  locked : V → Nat → B → Prop

/-! ## The three open parts -/

/-- **How votes are counted.** -/
structure Counting (V B : Type) where
  /-- `Majority s early all C`: in slot `s`, block `C` has a majority among the votes `all`, with
  support counted only from the votes `early`, which came in time. -/
  Majority : Nat → Votes V B → Votes V B → B → Prop
  /-- In slot `s`, the first set of validators outnumbers the second. -/
  Outnumber : Nat → Set V → Set V → Prop

/-- **A kind of lock.** -/
structure LockKind (V B : Type) where
  /-- After slot `j`, node `v` writes a lock of this kind on `X`. -/
  writes : Run V B → V → Nat → B → Prop
  /-- The lock binds votes in the slots `j + 2` to `j + life`. -/
  life : Nat
  /-- In slot `s`, the lock written after slot `j` still binds `X`. Always, unless the kind lets a
  node give up part of a lock. -/
  binds : Run V B → V → Nat → Nat → B → Prop := fun _ _ _ _ _ => True

/-- **How proposals are treated.** -/
structure Proposing (V B : Type) where
  /-- The votes of slot `s` that `v` uses to vote in slot `s + 1`. -/
  view : Run V B → V → Nat → Votes V B
  /-- `casts r s v H`: the vote of `v` in slot `s + 1` is as the rule asks of a voter with head
  `H`. -/
  casts : Run V B → Nat → V → B → Prop
  /-- How many honest proposers a slot can have. -/
  allowed : Run V B → Prop
  /-- The slot has one proposer, honest and awake, with this block. -/
  led : Run V B → Nat → B → Prop

/-! ## The rules -/

variable [PartialOrder B] [OrderBot B]

namespace Run

variable (c : Counting V B) (kinds : List (LockKind V B)) (p : Proposing V B) (r : Run V B)

/-- **The head** of node `v` for slot `s + 1`, given votes of slot `s`: the highest block that is a
lock of `v`, or has a majority and is on one chain with all locks of `v`. -/
structure Head (v : V) (s : Nat) (votes : Votes V B) (H : B) : Prop where
  aboveLocks : ∀ X, r.locked v (s + 1) X → X ≤ H
  aboveMajorities : ∀ C, c.Majority s votes votes C →
    (∀ X, r.locked v (s + 1) X → OneChain C X) → C ≤ H
  isOne : H = ⊥ ∨ r.locked v (s + 1) H ∨ c.Majority s votes votes H

/-- **The rules about blocks and about what nodes see.** They hold in every slot, whatever the
network does. -/
structure Net : Prop where
  /-- Two blocks below one block are on one chain. -/
  tree : ∀ a b d : B, a ≤ d → b ≤ d → OneChain a b
  /-- All vote for genesis in slot 0. -/
  start : ∀ v ∈ r.voters 0, r.vote 0 v = ⊥
  /-- Only members vote, and a voter votes once. -/
  genuine : ∀ v s d x X, (x, X) ∈ r.seen v s d →
    (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)
  /-- An awake node forgets no vote. -/
  keeps : ∀ s, ∀ v ∈ r.awake s, ∀ d d', d ≤ d' → r.seen v s d ⊆ r.seen v s d'
  /-- Who votes in a slot was awake in the one before. -/
  joined : ∀ s, r.voters (s + 1) ⊆ r.awake s
  /-- A proposal is a new block on its parent. -/
  onParent : ∀ s v, ∀ P ∈ r.received s v, P.parent < P.block

/-- **The rules that do not say what a result or a lock is**: those of `Net`, and how nodes vote and
propose. -/
structure Frame : Prop extends Run.Net r where
  /-- **Voting**: as the proposing rule asks of a voter with this head. -/
  votes : ∀ s, ∀ v ∈ r.voters (s + 1), ∃ H, r.Head c v s (p.view r v s) H ∧ p.casts r s v H
  /-- **Proposing**: an honest proposer builds on its head, and lists the votes it has seen. -/
  proposes : ∀ s q P, (q, P) ∈ r.leaders (s + 1) → q ∈ r.awake s ∧
    P.votes = r.seen q s 4 ∧ r.Head c q s P.votes P.parent
  proposers : p.allowed r

/-- **The rules of the protocol**: those of `Frame`, and what a node finds and holds. -/
structure Follows : Prop extends Run.Frame c p r where
  /-- **The result** of a slot is the highest block with a majority, if there is one. Support must
  have come within 2 delays, and all votes heard within 6 count. -/
  results : ∀ s, ∀ v ∈ r.awake s, ∀ C,
    c.Majority s (r.seen v s 2) (r.seen v s 6) C ↔ ∃ R, r.result v s = some R ∧ C ≤ R
  /-- A node that slept has no result. -/
  asleep : ∀ s, ∀ v ∉ r.awake s, r.result v s = none
  /-- **Locks**: a node holds the locks that it wrote, of any kind, while they bind. A lock written
  after slot `j` is known only in the middle of slot `j + 1`, so it binds from slot `j + 2`. -/
  locks : ∀ v s X, r.locked v s X ↔
    ∃ K ∈ kinds, ∃ j, j + 2 ≤ s ∧ s ≤ j + K.life ∧ K.writes r v j X ∧ K.binds r v j s X

/-- **A good slot**: the network delivers within one delay, from the votes of the slot until its
confirmation in the next slot, and voters outnumber the others. About the other slots nothing is
assumed, neither about messages nor about how many vote. -/
structure Good (s : Nat) : Prop where
  /-- Votes cast 1 delay after the start have arrived after 2. -/
  arrive : ∀ x ∈ r.voters s, ∀ v ∈ r.awake s, (x, r.vote s x) ∈ r.seen v s 2
  /-- What one awake node has, all have a delay later. -/
  relay : ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, ∀ d, 2 ≤ d → d ≤ 5 → r.seen v s d ⊆ r.seen w s (d + 1)
  /-- The next slot's honest proposals arrive, and no others. -/
  proposal : (r.leaders (s + 1)).Nonempty → ∀ v ∈ r.awake s,
    r.received (s + 1) v = {P | ∃ q, (q, P) ∈ r.leaders (s + 1)}
  /-- The voters outnumber the others. -/
  majority : c.Outnumber s (r.voters s) (r.others s)

/-- What the arguments of the carrying family read of the run. -/
def sys : Sys V B where
  voters := r.voters
  awake := r.awake
  vote := r.vote
  result := r.result
  wrote v j X := ∃ K ∈ kinds, K.writes r v j X
  bound := r.locked
  good := r.Good c
  led := p.led r

end Run

/-! ## A protocol of the family, and what it claims -/

/-- **A protocol**: one choice for each open part, and its numbers. -/
structure Protocol (V B : Type) where
  counting : Counting V B
  kinds : List (LockKind V B)
  proposing : Proposing V B
  /-- A lock that survives outages rests on this many results in a row. -/
  span : Nat
  /-- The longest that a lock binds. -/
  life : Nat
  /-- The longest outage that is survived ends at slot `m + hold`. -/
  hold : Nat
  /-- What survival of an outage assumes of the whole run, besides the shape of the outage. -/
  calm : Run V B → Prop := fun _ => True

namespace Protocol

variable (P : Protocol V B) (r : Run V B)

/-- The run follows the rules of the protocol. -/
def Follows : Prop := r.Follows P.counting P.kinds P.proposing

/-- What the claims read of a run. -/
def sys : Sys V B := r.sys P.counting P.kinds P.proposing

/-- **Safety**, also for recovery after a bad start (`Sys.Safe`). -/
def Safe : Prop := ∀ r, P.Follows r → (P.sys r).Safe (P.span + P.life)

/-- **Safety** of runs that are good from the start. -/
def SafeFromStart : Prop := ∀ r, P.Follows r → (P.sys r).SafeAt (P.span + P.life) 0

/-- **Progress**, also after a bad start (`Sys.Live`). -/
def Live : Prop := ∀ r, P.Follows r → (P.sys r).Live (P.span + P.life)

/-- **Progress** in runs that are good from the start. -/
def LiveFromStart : Prop := ∀ r, P.Follows r → (P.sys r).LiveAt (P.span + P.life) 0

/-- **The output survives an outage** (`Sys.Survives`). -/
def Survives : Prop := ∀ r, P.Follows r → P.calm r → (P.sys r).Survives P.span P.hold

end Protocol

end Consensus.Slate.Voting

end
