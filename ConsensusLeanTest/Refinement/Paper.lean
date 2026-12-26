module
public import ConsensusLean.Init
public import Mathlib.Data.Set.Card
public import Mathlib.Order.BoundedOrder.Basic

@[expose] public section

/-! # Goldilocks as a paper would state it

An experiment, not used by any other module. The participants are ideal: a fixed validator set, one
vote each, a given committee and a given proposer in every slot. The network is not: messages can be
late or lost for some slots, and nodes sleep and wake up.

`B` is the type of blocks, `⊥` is genesis, and `a ≤ b` means that `b` extends `a`. Time inside a
slot is counted in message delays: votes are cast 1 delay after its start, and a slot lasts 4.

Left out: how nodes store and send messages, confirmation before the end of a slot, fast locks,
giving up a lock before it expires, transactions, and how long finality takes. -/

namespace Consensus.Goldilocks.Test.Paper

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## Counting votes -/

/-- A set of votes, each a validator and the block that it voted for. -/
abbrev Votes (V B : Type) := Set (V × B)

/-- Two blocks are on one chain. -/
def OneChain (C D : B) : Prop := C ≤ D ∨ D ≤ C

/-- The validators heard from. -/
def heard (all : Votes V B) : Set V := {v | ∃ X, (v, X) ∈ all}

/-- The validators that support `C`: heard voting once only, in time, for an extension of `C`. -/
def support (early all : Votes V B) (C : B) : Set V :=
  {v | (∃ X, (v, X) ∈ early ∧ C ≤ X) ∧ ∀ X Y, (v, X) ∈ all → (v, Y) ∈ all → X = Y}

/-- More than half of the validators heard from support `C`. -/
def Majority (early all : Votes V B) (C : B) : Prop :=
  (heard all).ncard < 2 * (support early all C).ncard

/-! ## A run -/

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
  /-- The proposal that a node has received in the slot, if it is the only one. -/
  received : Nat → V → Option (Proposal V B)
  /-- The slot's proposer and its proposal, if the proposer is honest and awake. -/
  leader : Nat → Option (V × Proposal V B)
  /-- What a node finds in the votes of a slot, 6 delays after the slot's start. -/
  result : V → Nat → Option B

namespace Run

variable (r : Run V B) (k : Nat)

/-- **A lock.** In slot `s`, node `v` is locked on `X` if its results in `k` slots in a row extended
`X`, and the last of these slots, `j`, is at most `k` slots ago. The result of `j` is known only in
the middle of slot `j + 1`, so the lock counts from slot `j + 2` on. -/
def Locked (v : V) (s : Nat) (X : B) : Prop :=
  ∃ j, j + 2 ≤ s ∧ s ≤ j + k ∧ k ≤ j + 1 ∧
    ∀ i, j < i + k → i ≤ j → ∃ R, r.result v i = some R ∧ X ≤ R

/-- **The head** of node `v` in slot `s`, given votes of the slot before: the highest block that is
a lock of `v`, or has a majority and is on one chain with all locks of `v`. -/
structure Head (v : V) (s : Nat) (votes : Votes V B) (H : B) : Prop where
  aboveLocks : ∀ X, r.Locked k v s X → X ≤ H
  aboveMajorities : ∀ C, Majority votes votes C → (∀ X, r.Locked k v s X → OneChain C X) → C ≤ H
  isOne : H = ⊥ ∨ r.Locked k v s H ∨ Majority votes votes H

/-- The votes of slot `s` that `v` uses to vote in slot `s + 1`: those it had after 3 delays, and
those that the proposal lists and `v` has by now. -/
def view (v : V) (s : Nat) : Votes V B :=
  r.seen v s 3 ∪ {x | x ∈ r.seen v s 5 ∧ ∃ P, r.received (s + 1) v = some P ∧ x ∈ P.votes}

/-- **The rules of the protocol.** They hold in every slot, whatever the network does. -/
structure Follows : Prop where
  /-- Two blocks below one block are on one chain. -/
  tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b
  /-- Only members vote, and a voter votes once. -/
  genuine : ∀ v s d x X, (x, X) ∈ r.seen v s d →
    (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)
  /-- Nodes forget no vote. -/
  keeps : ∀ v s d d', d ≤ d' → r.seen v s d ⊆ r.seen v s d'
  /-- Who votes in a slot was awake in the one before. -/
  joined : ∀ s, r.voters (s + 1) ⊆ r.awake s
  /-- **The result** of a slot is the highest block with a majority, if there is one. Support must
  have come within 2 delays, and all votes heard within 6 count. -/
  results : ∀ s, ∀ v ∈ r.awake s, ∀ C,
    Majority (r.seen v s 2) (r.seen v s 6) C ↔ ∃ R, r.result v s = some R ∧ C ≤ R
  /-- A node that slept has no result. -/
  asleep : ∀ s, ∀ v ∉ r.awake s, r.result v s = none
  /-- A proposal extends its parent. -/
  onParent : ∀ s v P, r.received s v = some P → P.parent ≤ P.block
  /-- **Voting**: for the proposal if it sits on the voter's head, and else for the head. -/
  votes : ∀ s, ∀ v ∈ r.voters (s + 1), ∃ H, r.Head k v (s + 1) (r.view v s) H ∧
    ((∃ P, r.received (s + 1) v = some P ∧ P.parent = H ∧ r.vote (s + 1) v = P.block) ∨
      (∀ P, r.received (s + 1) v = some P → P.parent ≠ H) ∧ r.vote (s + 1) v = H)
  /-- **Proposing**: an honest proposer builds on its head, and lists the votes it has seen. -/
  proposes : ∀ s p P, r.leader (s + 1) = some (p, P) → p ∈ r.awake s ∧
    P.votes = r.seen p s 4 ∧ r.Head k p (s + 1) P.votes P.parent

/-- **A good slot**: the network delivers within one delay, and voters outnumber the others. The
other slots are an outage: there, nothing is assumed about messages. -/
structure Good (s : Nat) : Prop where
  /-- Votes cast 1 delay after the start have arrived after 2. -/
  arrive : ∀ x ∈ r.voters s, ∀ v ∈ r.awake s, (x, r.vote s x) ∈ r.seen v s 2
  /-- What one awake node has, all have a delay later. -/
  relay : ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, ∀ d, 2 ≤ d → r.seen v s d ⊆ r.seen w s (d + 1)
  /-- The next slot's honest proposal arrives. -/
  proposal : ∀ p P, r.leader (s + 1) = some (p, P) → ∀ v ∈ r.awake s, r.received (s + 1) v = some P
  /-- The voters outnumber the others. -/
  majority : (r.others s).ncard < (r.voters s).ncard

/-- **The output.** Node `v` confirms `C` in slot `s` if its result extends `C`, and `C` is on one
chain with its locks. So a node outputs nothing against a lock, but it keeps the result. -/
def Confirms (v : V) (s : Nat) (C : B) : Prop :=
  (∃ R, r.result v s = some R ∧ C ≤ R) ∧ ∀ X, r.Locked k v (s + 1) X → OneChain C X

/-- All voters of slot `s` vote for extensions of `C`. -/
def AllVoteFor (s : Nat) (C : B) : Prop := ∀ v ∈ r.voters s, C ≤ r.vote s v

end Run

/-! ## The claims -/

namespace Run

variable (r : Run V B) (k : Nat)

/-- From slot `g` on all slots are good, and slot `s` is late enough: if the run did not start well
(`g > 0`), locks from before `g` need time to expire. -/
def Settled (g s : Nat) : Prop := (∀ i, g ≤ i → r.Good i) ∧ g ≤ s ∧ (g = 0 ∨ g + 2 * k ≤ s + 2)

/-- **Safety**: all later votes extend what a node confirms, and any two confirmed blocks are on one
chain. With `g = 0` this is sleepy safety. With `g` the end of an outage it is recovery. -/
def Safe : Prop := ∀ g s v C, r.Settled k g s → r.Confirms k v s C →
  (∀ s' > s, r.AllVoteFor s' C) ∧
    ∀ s' v' C', r.Settled k g s' → r.Confirms k v' s' C' → OneChain C C'

/-- **Progress**: every awake node confirms an honest proposer's block in its slot. -/
def Live : Prop := ∀ g s p P, r.Settled k g s → r.leader (s + 1) = some (p, P) →
  ∀ v ∈ r.awake (s + 1), r.Confirms k v (s + 1) P.block

/-- **An outage** in the slots strictly between `m` and `e`, fewer than `k` in number. All other
slots are good. Whoever counts as a voter from its start until slot `e` was awake in the slots
`m - k` to `m`, and so holds the locks. Other honest members that vote then count among `others`. -/
structure Outage (m e : Nat) : Prop where
  before : ∀ i ≤ m, r.Good i
  after : ∀ i, e ≤ i → r.Good i
  short : m < e ∧ e ≤ m + k
  stayed : ∀ s, m < s → s ≤ e → ∀ v ∈ r.voters s, ∀ i, m ≤ i + k → i ≤ m → v ∈ r.awake i

/-- **The output survives an outage.** Let a node confirm `C` at least `k + 1` slots before it. Then
all later votes extend `C`, also those cast during the outage. From slot `e` on, every awake node
confirms `C` in every slot. And during the outage, a node that was awake before it confirms nothing
that conflicts with `C`. -/
def Survives : Prop := ∀ m e v s C, r.Outage k m e → s + k + 1 ≤ m → r.Confirms k v s C →
  (∀ s' > s, r.AllVoteFor s' C) ∧ (∀ s' ≥ e, ∀ w ∈ r.awake s', r.Confirms k w s' C) ∧
    ∀ w, (∀ i, m ≤ i + k → i ≤ m → w ∈ r.awake i) → ∀ s', m < s' → s' < e →
      ∀ D, r.Confirms k w s' D → OneChain C D

end Run

/-! ## Finality

Finality uses no clock and no network assumption. A chain, named by its last block, goes through
heights 1, 2, 3, and so on. All validators vote, not only a committee. -/

/-- What a chain records. A pair `(h, T)` is a height and a block. -/
structure Finality (V B : Type) where
  /-- The height that the chain has reached. -/
  height : B → Nat
  /-- The pair that the chain has finalized last, if any. -/
  final : B → Option (Nat × B)
  /-- The votes on the chain to leave height `h` with block `T`. -/
  leaving : B → Set (V × Nat × B)
  /-- The votes on the chain to finalize block `T` at height `h`. -/
  finalizing : B → Set (V × Nat × B)

namespace Finality

variable (f : Finality V B)

/-- Two thirds of all validators voted for the pair. -/
def TwoThirds (votes : Set (V × Nat × B)) (p : Nat × B) : Prop :=
  2 * Nat.card V ≤ 3 * {v | (v, p) ∈ votes}.ncard

/-- **The rules of finality.** -/
structure Rules : Prop where
  tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b
  /-- A chain leaves a height only with two thirds for one of its blocks. -/
  leave : ∀ b h, 1 ≤ h → h < f.height b → ∃ T ≤ b, TwoThirds (f.leaving b) (h, T)
  /-- A chain finalizes one of its blocks at a height that it has left, with two thirds to leave the
  height with that block, and two thirds to finalize it. -/
  finalize : ∀ b h T, f.final b = some (h, T) → 1 ≤ h ∧ h < f.height b ∧ T ≤ b ∧
    TwoThirds (f.leaving b) (h, T) ∧ TwoThirds (f.finalizing b) (h, T)

/-- **The offence**: a vote to finalize a block at a height, and one to leave that height with
another block. Honest validators never do this. -/
def Offends (v : V) : Prop :=
  ∃ b b' h T T', T ≠ T' ∧ (v, h, T) ∈ f.finalizing b ∧ (v, h, T') ∈ f.leaving b'

/-- **Accountable safety**, on any network and with any number of faults: if two finalized blocks
are not on one chain, a third of the validators has committed the offence. -/
def Accountable : Prop := ∀ b b' p p', f.final b = some p → f.final b' = some p' →
  ¬ OneChain p.2 p'.2 → Nat.card V ≤ 3 * {v | f.Offends v}.ncard

/-- **Honest validators vote to leave a height only with blocks they are locked on.** -/
def FromLocks (r : Run V B) (k : Nat) (honest : Set V) : Prop :=
  ∀ b h T, ∀ v ∈ honest, (v, h, T) ∈ f.leaving b → ∃ s, r.Locked k v s T

/-- **Finality never leaves the confirmed chain**, also through an outage, if more than a third of
the validators are honest. -/
def Agrees (r : Run V B) (k : Nat) : Prop := ∀ honest, f.FromLocks r k honest →
  3 * honestᶜ.ncard < 2 * Nat.card V → ∀ m e v s C, r.Outage k m e → s + k + 1 ≤ m →
    r.Confirms k v s C → ∀ b p, f.final b = some p → OneChain C p.2

end Finality

end Consensus.Goldilocks.Test.Paper
end
