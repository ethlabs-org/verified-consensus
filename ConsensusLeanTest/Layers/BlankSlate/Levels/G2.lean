module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.S2

@[expose] public section

/-! # G2. Voting with locks at node level

The level of `Levels/S2` with messages and their delays. A node keeps the votes of the slot that it
closes, each with the delay at which it arrived, and what it has seen of a slot is what it keeps.
The network says after how many delays each vote reaches each node. The memory of a node, sleep and
restarts are those of `S2`.

So the link to `S2` is to forget the delays (`Exec.below`), and two rules of the paper level about
what nodes see become theorems of this level (`seen_keeps`, `seen_genuine` in the proofs).

Left out: the node's clock within a slot, how messages are relayed, and how proposals travel. -/

namespace Consensus.Slate.G2

open Consensus.Slate.Voting Consensus.Slate.Carry

variable {V B : Type}

/-- A vote that a node holds: who cast it, for which block, and how many delays after the start of
its slot it arrived. -/
structure Held (V B : Type) where
  voter : V
  block : B
  delay : Nat

/-- The votes that arrived within `d` delays. -/
def within (l : List (Held V B)) (d : Nat) : Votes V B :=
  {x | ∃ h ∈ l, h.delay ≤ d ∧ x = (h.voter, h.block)}

/-- **An execution**: one of the level below, the votes that each node holds when it closes each
slot, and the network. -/
structure Exec (V B : Type) where
  below : S2.Exec V B
  held : V → Nat → List (Held V B)
  /-- **The network**: the vote of `x` for `X` in slot `s` reaches `v` after this many delays from
  the start of the slot, or never. -/
  reaches : V → Nat → V → B → Option Nat

variable [PartialOrder B] [OrderBot B]

/-- **The rules of an execution.** -/
structure Exec.Valid (e : Exec V B) (c : Counting V B) (p : Proposing V B) (span life : Nat) :
    Prop where
  /-- The rules of the level below. -/
  below : e.below.Valid c p span life
  /-- A node holds exactly the votes that reached it within 6 delays. -/
  holds : ∀ s v h, h ∈ e.held v s ↔ e.reaches v s h.voter h.block = some h.delay ∧ h.delay ≤ 6
  /-- What a node has seen of a slot after `d` delays is what it holds from within `d` delays. -/
  sees : ∀ v s d, e.below.run.seen v s d = within (e.held v s) d
  /-- Only members vote, and what reaches a node from a voter is its vote. -/
  genuine : ∀ v s x X d, e.reaches v s x X = some d →
    (x ∈ e.below.run.voters s ∨ x ∈ e.below.run.others s) ∧
      (x ∈ e.below.run.voters s → X = e.below.run.vote s x)

end Consensus.Slate.G2

end
