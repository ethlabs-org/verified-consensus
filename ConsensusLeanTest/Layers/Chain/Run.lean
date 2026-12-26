module
public import ConsensusLeanTest.Layers.Chain.Claims
public import ConsensusLeanTest.Layers.Chain.Held

@[expose] public section

/-! # An available chain with votes and locks

A slot has a proposer and a committee. The members vote for the head of the chain, and a node
confirms a block once more than half of the votes of a slot support it. Locks are blocks that bind a
node's vote, so that it stays on the confirmed chain when messages are lost.

Left open here, and named in `Parts`, is how votes are counted, how results and heads are found,
which blocks a node is locked on, and what it does with proposals. A level fills this in.

`B` is the type of blocks, `⊥` is genesis, and `a ≤ b` means that `b` extends `a`. Time inside a
slot is counted in message delays: votes are cast 1 delay after its start, and a slot lasts 4. The
network is not ideal: messages can be late or lost, and nodes sleep and wake up. -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## What a level fills in -/

/-! ## A run -/

/-- What happens. -/
structure Run (V B : Type) where
  /-- The committee members of the slot that vote as the protocol says. -/
  voters : Nat → Set V
  /-- The other members that may vote: the faulty ones, and in an outage also honest ones that
  slept too long to hold the locks. -/
  others : Nat → Set V
  /-- `up s d`: the honest nodes awake from the start of slot `s` until `d` delays later. After 4
  delays a node may propose in slot `s + 1`, after 5 it votes there, and after 6 it counts slot `s`.
  It may fall asleep after each of these. -/
  up : Nat → Nat → Set V
  /-- The vote of a voter. -/
  vote : Nat → V → B
  /-- `seen v s d`: the votes of slot `s` that node `v` has `d` delays after the slot's start. -/
  seen : V → Nat → Nat → Votes V B
  /-- `has v t`: the blocks that node `v` has `t` delays after the start of slot 0. -/
  has : V → Nat → Set B
  /-- The root of a node at a time: a block below which it never goes back. -/
  root : V → (time : Nat) → B
  /-- The voters of a slot that vote early, before 1 delay is over. For such a voter of slot `s + 1`
  read "5 delays after the start of slot `s`" as "when it votes", for its votes, blocks, root and
  limits. -/
  early : Nat → Set V
  /-- What a node finds in the votes of a slot, 6 delays after the slot's start, if anything. -/
  result : V → Nat → Option B
  /-- The proposals that a node has received in the slot. -/
  received : Nat → V → Set (Proposal V B)
  /-- The slot's honest and awake proposers, with their proposals. -/
  leaders : Nat → Set (V × Proposal V B)

namespace Run

variable (r : Run V B)

/-- The honest nodes awake from the start of the slot until they have counted it. -/
def awake (s : Nat) : Set V := r.up s 6

/-- **What node `v` reads at a time** in the votes of slot `s` that it had `d` delays after its
start. A vote is resolved if the node had its block by then too, and this block extends the root
that the node has when it reads. -/
def look (v : V) (s d time : Nat) : Look V B where
  all := r.seen v s d
  resolved := {x ∈ r.seen v s d | x.2 ∈ r.has v (4 * s + d) ∧ r.root v time ≤ x.2}
  time := time

/-- The votes of slot `s` that `v` takes from proposals in slot `s + 1`. It takes a listed vote only
if it has it by now, or has seen two other votes of the same sender. -/
def taken (b : Ballot V B) (v : V) (s : Nat) : Set (Proposal V B × V × B) :=
  {x | x.1 ∈ b.takes (s + 1) v (r.received (s + 1) v) ∧ x.2 ∈ x.1.votes.all ∧
    (x.2 ∈ r.seen v s 5 ∨ x.2.1 ∈ votedTwice (r.seen v s 5))}

/-- **The votes of slot `s` that `v` uses to vote in slot `s + 1`**: those it had after 3 delays,
and those that it takes from proposals. A vote that it takes is resolved if it was so for the
proposer, and the node has the block too, above its root. -/
def view (b : Ballot V B) (v : V) (s : Nat) : Look V B where
  all := (r.look v s 3 (4 * s + 5)).all ∪ Prod.snd '' r.taken b v s
  resolved := (r.look v s 3 (4 * s + 5)).resolved ∪ Prod.snd '' {x ∈ r.taken b v s |
    x.2 ∈ x.1.votes.resolved ∧ x.2.2 ∈ r.has v (4 * s + 5) ∧ r.root v (4 * s + 5) ≤ x.2.2}
  time := 4 * s + 5

/-- **The vote domain**: among these blocks `v` looks for a head to vote for in slot `s + 1`. They
are the blocks that it had after 3 delays of slot `s`, and those up to a proposal of slot `s + 1`.
Any other block that comes later is too late for this vote. -/
def domain (v : V) (s : Nat) : Set B := {C ∈ r.has v (4 * s + 5) | C ∈ r.has v (4 * s + 3) ∨
  ∃ Q ∈ r.received (s + 1) v, C ≤ Q.block}

/-- What a node wrote down about each slot. -/
def notes (v : V) (s : Nat) : Note V B :=
  ⟨(r.look v s 2 (4 * s + 6)).resolved, r.seen v s 6, r.result v s⟩

/-- The votes of slot `s` that `v` used when it voted. A node that slept used none. -/
def used (b : Ballot V B) (v : V) (s : Nat) : Look V B where
  all := {x ∈ (r.view b v s).all | v ∈ r.up s 5}
  resolved := {x ∈ (r.view b v s).resolved | v ∈ r.up s 5}
  time := 4 * s + 5

/-- What node `v` did. -/
def diary (b : Ballot V B) (v : V) : Diary V B :=
  ⟨r.notes v, r.used b v, fun s => v ∈ r.up s 5⟩

end Run

/-! ## What a level fills in -/

/-- What a node makes of the votes of a slot. -/
structure Count (V B : Type) where
  /-- How much a set of validators counts in a slot. -/
  size : Nat → Set V → Nat
  /-- The blocks that a node finds confirmed. Its result is the highest of them. -/
  finds : V → Nat → (early all : Votes V B) → Set B
  /-- What a node outputs when it finds nothing in a slot, if anything. -/
  fallback : V → Nat → Option B
  /-- The heads that a node with these locks may choose. -/
  heads : V → Nat → (locks : Set B) → Look V B → Set B
  /-- The root of a node at a time. This is genesis, unless finality says more. -/
  root : V → (time : Nat) → B
  /-- The blocks for which a voter may vote in slot `s + 1` if they are proposed. These are all,
  unless finality says less. -/
  enters : V → Nat → Set B

/-- The parts of a level. -/
structure Parts (V B : Type) extends Count V B where
  ballot : Ballot V B
  /-- `binds r v s S`: the blocks that bind the vote of node `v` in slot `s + 1` when it uses these
  votes `S` of slot `s`. -/
  binds : Run V B → V → Nat → Look V B → Set B
  /-- `vetoes r v s`: the blocks on which node `v` holds a lock when it has counted slot `s`. They
  stop what it outputs then. -/
  vetoes : Run V B → V → Nat → Set B
  /-- `holds r v s`: the blocks on which node `v` holds a lock in slot `s`, before its vote in slot
  `s + 1` moves them. -/
  holds : Run V B → V → Nat → Set B

/-- **Counting by majority**: confirmed is what more than half support, and the head is the highest
such block that fits the locks. -/
def byMajority (size : Nat → Set V → Nat) : Count V B where
  size := size
  finds _ s early all := {C | Majority size s early all C}
  fallback _ _ := none
  heads _ s locks S := {H | IsHead size locks s S H}
  root _ _ := ⊥
  enters _ _ := Set.univ

/-- **The level with these locks**: what binds a node are the blocks of the locks that it holds. -/
noncomputable def Count.with (c : Count V B) (Λ : Locks V B) (b : Ballot V B) : Parts V B where
  toCount := c
  ballot := b
  binds r v s S := Lock.block '' Λ.moved v s S (Λ.held v (r.diary b v) s)
  vetoes r v s := Lock.block '' Λ.left v s (r.used b v s) (Λ.held v (r.diary b v) s)
  holds r v s := Lock.block '' Λ.held v (r.diary b v) s

/-- A level that counts by majority. -/
noncomputable abbrev simple (size : Nat → Set V → Nat) (Λ : Locks V B) (b : Ballot V B) :
    Parts V B :=
  (byMajority size).with Λ b

/-! ## The rules -/

namespace Run

variable (r : Run V B)

/-- **A slot on time**: its votes arrive, with their blocks, and voters outnumber the others. -/
structure OnTime (c : Count V B) (s : Nat) : Prop where
  /-- Votes cast 1 delay after the start have arrived after 2. -/
  arrive : ∀ x ∈ r.voters s, ∀ v ∈ r.up s 2, (x, r.vote s x) ∈ r.seen v s 2
  /-- And so have their blocks, unless the node's root is against them. -/
  blocks : ∀ x ∈ r.voters s, ∀ v ∈ r.up s 2, c.root v (4 * s + 2) ≤ r.vote s x →
    r.vote s x ∈ r.has v (4 * s + 2)
  /-- The voters outnumber the others. -/
  majority : c.size s (r.others s) < c.size s (r.voters s)

/-- **A good slot**: it is on time, and the network goes on to deliver within one delay until the
slot is confirmed in the next one. About the other slots nothing is assumed, neither about messages
nor about how many vote. -/
structure Good (c : Count V B) (s : Nat) : Prop extends r.OnTime c s where
  /-- What one awake node has, all have a delay later: votes, or two others of the same sender, and
  blocks, unless their root is against them. This holds too if the first node then falls asleep. Who
  votes early did not wait so long. -/
  relay : ∀ d, 2 ≤ d → d ≤ 5 → ∀ v ∈ r.up s d, ∀ w ∈ r.up s (d + 1),
    (d = 4 → w ∉ r.early (s + 1)) →
    Backed (r.seen v s d) (r.seen w s (d + 1)) ∧ ∀ b ∈ r.has v (4 * s + d),
      c.root w (4 * s + (d + 1)) ≤ b → b ∈ r.has w (4 * s + (d + 1))
  /-- The blocks for which voters of earlier slots voted are there after 3 delays, unless the node's
  root is against them. The voters passed them on before they voted. -/
  earlier : ∀ i < s, ∀ x ∈ r.voters i, ∀ v ∈ r.up s 3, c.root v (4 * s + 3) ≤ r.vote i x →
    r.vote i x ∈ r.has v (4 * s + 3)
  /-- The next slot's honest proposals arrive, unless the node's root is against their block. -/
  proposal : ∀ x ∈ r.leaders (s + 1), ∀ v ∈ r.up s 5, v ∉ r.early (s + 1) →
    c.root v (4 * s + 5) ≤ x.2.block → x.2 ∈ r.received (s + 1) v

variable (P : Parts V B)

/-- The blocks that bind the vote of `v` in slot `s`. -/
def locks (v : V) : (s : Nat) → Set B
  | 0 => ∅
  | s + 1 => P.binds r v s (r.used P.ballot v s)

/-- A head of node `v` in slot `s + 1`, given votes of slot `s`. -/
def Head (v : V) (s : Nat) (S : Look V B) (H : B) : Prop :=
  H ∈ P.heads v s (P.binds r v s S) S

/-- **The proposals that `v` may vote for** in slot `s + 1`: those that it received, without those
that finality rules out. It takes votes from the others too. -/
def «open» (v : V) (s : Nat) : Set (Proposal V B) :=
  {Q ∈ r.received (s + 1) v | Q.block ∈ P.enters v s}

omit [PartialOrder B] [OrderBot B] in
theorem open_all {v : V} {s : Nat} (h : P.enters v s = Set.univ) :
    r.open P v s = r.received (s + 1) v :=
  Set.ext fun _ => ⟨And.left, fun hQ => ⟨hQ, h ▸ trivial⟩⟩

/-- **The rules of the protocol.** They hold in every slot, whatever the network does. -/
structure Follows : Prop where
  tree : Tree B
  /-- All vote for genesis in slot 0. -/
  start : ∀ v ∈ r.voters 0, r.vote 0 v = ⊥
  /-- Only members vote, and a voter votes once. -/
  genuine : ∀ v s d x X, (x, X) ∈ r.seen v s d →
    (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)
  /-- Who is awake for long was awake for less. -/
  before : ∀ s d d', d ≤ d' → r.up s d' ⊆ r.up s d
  /-- While it is awake a node forgets no vote of a slot until it has counted it, and no node ever
  forgets a block. -/
  keeps : ∀ s d', d' ≤ 6 → ∀ v ∈ r.up s d', ∀ d ≤ d', r.seen v s d ⊆ r.seen v s d'
  stores : ∀ v t t', t ≤ t' → r.has v t ⊆ r.has v t'
  roots : ∀ v t, r.root v t = P.root v t
  /-- A root never moves back. -/
  climbs : ∀ v t t', t ≤ t' → P.root v t ≤ P.root v t'
  /-- Who votes in a slot was awake from the start of the one before. -/
  joined : ∀ s, r.voters (s + 1) ⊆ r.up s 5
  /-- **The result** of a slot is the highest block that the votes confirm, if there is one.
  Support must have come within 2 delays, and all votes heard within 6 count. -/
  results : ∀ s, ∀ v ∈ r.awake s, ∀ C,
    C ∈ P.finds v s (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) ↔
      ∃ R, r.result v s = some R ∧ C ≤ R
  /-- A node that did not count has no result. -/
  asleep : ∀ s, ∀ v ∉ r.awake s, r.result v s = none
  /-- A proposal is a new block on its parent, and comes with this block. -/
  onParent : ∀ s v, ∀ Q ∈ r.received s v, Q.parent < Q.block ∧ Q.block ∈ r.has v (4 * s + 1)
  /-- **Voting**: from the head, as the ballot says. A node votes early only for a proposal. -/
  votes : ∀ s, ∀ v ∈ r.voters (s + 1), ∃ H, r.Head P v s (r.view P.ballot v s) H ∧
    P.ballot.picks (s + 1) v (r.open P v s) H (r.vote (s + 1) v) ∧
      (v ∈ r.early (s + 1) → ∃ Q ∈ r.received (s + 1) v, r.vote (s + 1) v = Q.block)
  /-- **Proposing**: an honest proposer builds on its head, and lists the votes it has seen. -/
  proposes : ∀ s p Q, (p, Q) ∈ r.leaders (s + 1) → p ∈ r.up s 4 ∧ Q.parent < Q.block ∧
    Q.votes = r.look p s 4 (4 * s + 4) ∧ ∃ H, r.Head P p s Q.votes H ∧
      P.ballot.builds (s + 1) p H Q.parent

/-- **The output** of node `v` when it counts slot `s`, before it looks at its locks: its result,
or what it falls back to if it has none. -/
def Outputs (v : V) (s : Nat) (R : B) : Prop :=
  r.result v s = some R ∨ r.result v s = none ∧ v ∈ r.awake s ∧ P.fallback v s = some R

/-- **Confirming.** Node `v` confirms `C` in slot `s` if its output extends `C`, and `C` is on one
chain with its locks. So a node confirms nothing against a lock, but it keeps the result. -/
def Confirms (v : V) (s : Nat) (C : B) : Prop :=
  (∃ R, r.Outputs P v s R ∧ C ≤ R) ∧ ∀ X ∈ P.vetoes r v s, OneChain C X

/-- Slot `s + 1` has one proposer only, `p`. It is honest and awake, and proposes `Q`. -/
def OnlyLeader (s : Nat) (p : V) (Q : Proposal V B) : Prop :=
  r.leaders (s + 1) = {(p, Q)} ∧ ∀ v ∈ r.up s 5, r.received (s + 1) v ⊆ {Q}

/-- The outcome, about which the claims are made. -/
def outcome : Outcome V B :=
  ⟨r.Good P.toCount, r.OnTime P.toCount, r.awake, r.voters, r.vote, r.Confirms P, r.OnlyLeader,
    fun v s => ∀ S : Look V B, S.resolved ⊆ S.all → ∃ H, r.Head P v s S H⟩

end Run

end Consensus.Layers.Chain
end
