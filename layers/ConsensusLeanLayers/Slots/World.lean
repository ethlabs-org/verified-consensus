module
public import ConsensusLean.Spec.Problem.Regimes
public import ConsensusLeanLayers.Chain.Votes

@[expose] public section

/-! # Today's world, read in slots

The voting chain speaks of slots: who votes in a slot, who is awake in it, and whether it is *good*.
Today's execution model speaks of times: which messages arrive by when (`CommLog`), and who is
ready, awake or faulty at each time (`EnvPoint`). This file reads the first off the second, for any
protocol with slots of 4 message delays. It knows no node state: what a vote is, which messages
carry it and which votes a node has admitted are given, and so are the messages that bring a block,
the blocks that a node has taken and those that it still takes.

Slot `s` starts at time `4·Δ·s`. Votes are cast 1 delay into the slot or earlier, and it is counted
6 delays into it, which is 2 delays into the next. Who votes in a slot is read off the messages:
the committee members that have sent their vote 1 delay into it. Whoever is on duty then votes
(`Sends.casts`): it is honest and has been awake for long enough. Today's conditions count the
members that are ready, 1 or 2 delays into the slot. They are on duty, so there are at least as
many voters. A voter may fall asleep right after its vote, so what a slot gives is said of
the nodes that are awake for long enough (`up`), as in the chain.

`Map` states what today's situations give in these words, and what the nodes owe for it. -/

namespace Consensus.Layers.Slots

open Consensus

/-- **A world with slots**: today's environment and messages, and how a family with slots reads
them. `M` are the messages and `B` the blocks. -/
structure World (V M B : Type) where
  point : EnvPoint V
  log : CommLog V M
  /-- The committee whose participation is watched at each time, as in today's regimes. -/
  watched : Time → Finset V
  /-- A member is ready after this long awake, and one time unit. -/
  catchUp : Time
  /-- Who is faulty this much later counts as faulty already. -/
  ahead : Time
  /-- Who was awake this long ago, and is not ready, counts among the others. `0`: nobody. -/
  back : Time
  /-- What a voter votes for in a slot. -/
  vote : Nat → V → B
  /-- The message carries this vote of the slot: the vote as its voter sends it, or as a node
  passes it on. -/
  carries : M → Nat → V → B → Prop
  /-- The votes of slot `s` that node `v` has admitted before `d` delays into it. -/
  seen : V → Nat → Nat → Set (V × B)
  /-- The message brings this block, with the chain below it. Nodes pass blocks on like this. -/
  brings : M → B → Prop
  /-- The blocks that a node has taken by the end of a time. -/
  taken : V → Time → Set B
  /-- The blocks that extend the root of a node at the end of a time. A node refuses every other
  block. -/
  rooted : V → Time → Set B
  /-- The validators that are selected to propose in a slot. -/
  leader : Nat → Set V
  /-- The honest proposers of a slot, each with the message that carries its proposal. -/
  proposed : Nat → Set (V × M)

namespace World

variable {V M B : Type} [Fintype V] [DecidableEq V] (w : World V M B)

/-- The time `d` message delays into slot `s`. -/
def time (s d : Nat) : Time := ((4 * s + d : Nat) : Time) * w.point.env.ΔAC

/-- The committee of a slot. -/
def committee (s : Nat) : Finset V := w.watched (w.time s 2)

/-- The world as the slot counts it: who turns faulty within the look-ahead is faulty already. -/
def view (s : Nat) : EnvPoint V := w.point.retain (w.point.lookAhead w.ahead (w.time s 2))

/-- The members that are ready 2 delays into the slot. -/
noncomputable def ready (s : Nat) : Finset V :=
  (w.view s).readyAt w.catchUp (w.time s 2) ∩ w.committee s

open Classical in
/-- **The members on duty** in a slot: they are honest, and they have been awake for the catch-up
until the slot's votes are cast, 1 delay into it. What they do later does not matter: they may
fall asleep right after the vote. -/
noncomputable def onDuty (s : Nat) : Finset V :=
  (w.committee s).filter fun x => (w.view s).HonestAt x (w.time s 2) ∧
    w.point.AwakeOnClosed x (max 0 (w.time s 2 - w.catchUp - 1)) (w.time s 1)

omit [Fintype V] [DecidableEq V] in
open Classical in
/-- Who is on duty. -/
theorem mem_onDuty {s : Nat} {x : V} : x ∈ w.onDuty s ↔
    x ∈ w.committee s ∧ (w.view s).HonestAt x (w.time s 2) ∧
      w.point.AwakeOnClosed x (max 0 (w.time s 2 - w.catchUp - 1)) (w.time s 1) := by
  unfold onDuty
  exact Finset.mem_filter

/-- Validator `x` sends its vote of slot `s` at time `t`. -/
def Votes (s : Nat) (x : V) (t : Time) : Prop :=
  ∃ m, w.carries m s x (w.vote s x) ∧ w.log.sent x m t

open Classical in
/-- **The voters** of a slot: the members that have sent their vote 1 delay into it and stay
honest. With a look-back only those of them count that have been awake for the catch-up until the
slot started: a node that slept longer may not hold the locks. -/
noncomputable def voters (s : Nat) : Finset V :=
  (w.committee s).filter fun x => (w.view s).HonestAt x (w.time s 2) ∧
    (∃ t ≤ w.time s 1, w.Votes s x t) ∧
    (w.back ≤ 0 ∨ w.point.AwakeOnClosed x (max 0 (w.time s 2 - w.catchUp - 1)) (w.time s 0))

omit [Fintype V] [DecidableEq V] in
open Classical in
/-- What a voter is. -/
theorem mem_voters {s : Nat} {x : V} : x ∈ w.voters s ↔
    x ∈ w.committee s ∧ (w.view s).HonestAt x (w.time s 2) ∧ (∃ t ≤ w.time s 1, w.Votes s x t) ∧
      (w.back ≤ 0 ∨ w.point.AwakeOnClosed x (max 0 (w.time s 2 - w.catchUp - 1)) (w.time s 0)) := by
  unfold voters
  exact Finset.mem_filter

/-- **The others**: the faulty members, and with a look-back also the members that were awake
within it, up to the slot's votes, and are no voters. -/
noncomputable def others (s : Nat) : Finset V :=
  if w.back ≤ 0 then (w.view s).faultyAt (w.time s 2) ∩ w.committee s
  else (((w.view s).readyAt w.catchUp (w.time s 2) ∪
    (w.view s).awakeIn (max 0 (w.time s 2 - w.back)) (w.time s 1) ∪
    (w.view s).faultyAt (w.time s 2)) ∩ w.committee s) \ w.voters s

/-- `up s d`: the nodes that are honest `d` delays into slot `s` and awake from its start until
then (`Chain.Run.up`). After 4 delays a node may propose in the next slot, after 5 it votes there,
and after 6 it counts slot `s`. -/
def up (s d : Nat) : Set V :=
  {v | w.point.HonestAt v (w.time s d) ∧ w.point.AwakeOnClosed v (w.time s 0) (w.time s d)}

/-- **Awake in a slot**: honest when it is counted, and awake from its start until then. -/
def awake (s : Nat) : Set V := w.up s 6

/-- **A message that nodes pass on**: it carries a vote or brings a block. Today such a message
bears the signature of the node that sends it. -/
def Passes (m : M) : Prop := (∃ s x X, w.carries m s x X) ∨ ∃ b, w.brings m b

/-- The transactions that users gave a node during slot `s`, while it was honest and awake
(`Chain.Outside.asked`). -/
def asked (v : V) (s : Nat) : Set Tx :=
  {x | ∃ τ, w.time s 0 ≤ τ ∧ τ < w.time (s + 1) 0 ∧ w.point.HonestAt v τ ∧
    w.point.env.awake v τ = true ∧ x ∈ w.point.submit v τ}

/-- The transactions that a node has at the start of slot `s`, from users or from other nodes
(`Chain.Outside.has`). -/
def has (v : V) (s : Nat) : Set Tx := {x | w.log.TxHeld v x (w.time s 0)}

/-- **The honest proposals that a node has received** 1 delay into slot `s`, when it votes: it has
the message, and the block that the message brings extends its root (`Chain.Run.received`, as far
as honest proposers go). -/
def received (s : Nat) (v : V) : Set (V × M) :=
  {x | x ∈ w.proposed s ∧ w.log.Held w.point v x.2 (w.time s 1 - 1) ∧
    ∀ b, w.brings x.2 b → b ∈ w.rooted v (w.time s 1 - 1)}

/-- **A slot on time**, in the words of the chain (`Chain.Run.OnTime`, counting by number). -/
structure OnTime (s : Nat) : Prop where
  /-- Votes cast 1 delay after the start are admitted after 2. -/
  arrive : ∀ x ∈ w.voters s, ∀ v ∈ w.up s 2, (x, w.vote s x) ∈ w.seen v s 2
  /-- So is the block that each of these votes is for, unless the node's root is against it. A
  vote supports a block only at a node that has the block. -/
  block : ∀ x ∈ w.voters s, ∀ v ∈ w.up s 2, w.vote s x ∈ w.rooted v (w.time s 2 - 1) →
    w.vote s x ∈ w.taken v (w.time s 2 - 1)
  /-- The voters outnumber the others. -/
  majority : (w.others s).card < (w.voters s).card

/-- **A good slot**, in the words of the chain (`Chain.Run.Good`). Each part names the nodes that
it is about, so it holds too for a node that then falls asleep. It speaks only of times that the run
reaches. So the last slot of a run can be good before it is counted. -/
structure Good (s : Nat) : Prop extends w.OnTime s where
  /-- What one node has admitted, all have a delay later, or two other votes of the same
  validator. -/
  relay : ∀ d, 2 ≤ d → d ≤ 5 → w.time s (d + 1) ≤ w.point.horizon → ∀ v ∈ w.up s d,
    ∀ u ∈ w.up s (d + 1), Chain.Backed (w.seen v s d) (w.seen u s (d + 1))
  /-- The blocks that one node has, all have a delay later, unless their root is against it. -/
  blocks : ∀ d, 2 ≤ d → d ≤ 5 → w.time s (d + 1) ≤ w.point.horizon → ∀ v ∈ w.up s d,
    ∀ u ∈ w.up s (d + 1), ∀ b ∈ w.taken v (w.time s d - 1), b ∈ w.rooted u (w.time s (d + 1) - 1) →
      b ∈ w.taken u (w.time s (d + 1) - 1)
  /-- What an honest node has sent, all have a delay later: votes, or two others of the same
  validator, and blocks, unless their root is against them. So it doesn't matter if the node falls
  asleep right after it sent them, as after an early vote. -/
  sent : ∀ d, 2 ≤ d → d ≤ 5 → w.time s (d + 1) ≤ w.point.horizon →
    ∀ v m t, w.log.sent v m t → w.point.HonestAt v t → t ≤ w.time s d →
    ∀ u ∈ w.up s (d + 1), (∀ x X, w.carries m s x X →
      (x, X) ∈ w.seen u s (d + 1) ∨ x ∈ Chain.votedTwice (w.seen u s (d + 1))) ∧
        ∀ b, w.brings m b → b ∈ w.rooted u (w.time s (d + 1) - 1) →
          b ∈ w.taken u (w.time s (d + 1) - 1)
  /-- The blocks for which voters of earlier slots voted are there after 3 delays, unless the node's
  root is against them. -/
  earlier : w.time s 3 ≤ w.point.horizon → ∀ i < s, ∀ x ∈ w.voters i, ∀ v ∈ w.up s 3,
    w.vote i x ∈ w.rooted v (w.time s 3 - 1) → w.vote i x ∈ w.taken v (w.time s 3 - 1)
  /-- The block of each honest proposal of the next slot is there within a delay, unless the
  node's root is against it. -/
  proposal : w.time s 5 ≤ w.point.horizon → ∀ x ∈ w.proposed (s + 1), ∀ v ∈ w.up s 5,
    ∀ b, w.brings x.2 b → b ∈ w.rooted v (w.time (s + 1) 1 - 1) →
      b ∈ w.taken v (w.time (s + 1) 1 - 1)

end World

end Consensus.Layers.Slots
end
