module
public import ConsensusLean.Init
public import Mathlib.Order.Basic

@[expose] public section

/-! # The carrying family: what the arguments use of a slot protocol

A family of protocols given by laws, not by text. A member is any protocol with slots in which
validators vote for blocks, find a result in the votes of a slot, and are bound by locks. This file
has the few facts of a run that the claims and the arguments read (`Sys`), and the claims. How votes
are counted, what a lock is and who proposes are not here: `Laws` says what must hold of them.

`B` are the blocks and `a ≤ b` means that `b` extends `a`. -/

namespace Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B]

/-- Two blocks are on one chain. -/
def OneChain (C D : B) : Prop := C ≤ D ∨ D ≤ C

/-- **What the arguments read of a run.** -/
structure Sys (V B : Type) where
  /-- Who votes in a slot as the protocol says. -/
  voters : Nat → Set V
  /-- The honest nodes awake in a slot. -/
  awake : Nat → Set V
  /-- The vote of a voter. -/
  vote : Nat → V → B
  /-- What a node finds in the votes of a slot. -/
  result : V → Nat → Option B
  /-- After slot `j`, the node writes a lock on the block. -/
  wrote : V → Nat → B → Prop
  /-- In slot `s`, the node holds a lock on the block. -/
  bound : V → Nat → B → Prop
  /-- The network and the participation of the slot are good. -/
  good : Nat → Prop
  /-- The slot has one proposer, honest and awake, with this block. -/
  led : Nat → B → Prop

namespace Sys

variable (S : Sys V B)

/-- All voters of the slot vote for extensions of `C`. -/
def AllVoteFor (s : Nat) (C : B) : Prop := ∀ v ∈ S.voters s, C ≤ S.vote s v

/-- **The output.** A node confirms `C` in slot `s` if its result extends `C` and `C` is on one
chain with its locks. -/
def Confirms (v : V) (s : Nat) (C : B) : Prop :=
  (∃ R, S.result v s = some R ∧ C ≤ R) ∧ ∀ X, S.bound v (s + 1) X → OneChain C X

/-- From slot `g` on all slots are good, and slot `s` is late enough: if the run did not start well
(`g > 0`), locks from before `g` need `need - 2` slots to expire. -/
def Settled (need g s : Nat) : Prop :=
  (∀ i, g ≤ i → S.good i) ∧ g ≤ s ∧ (g = 0 ∨ g + need ≤ s + 2)

/-- **Safety** from a first good slot `g`: later voters vote for extensions of what a node confirms,
every awake node confirms it in all later slots, and any two confirmed blocks are on one chain. -/
def SafeAt (need g : Nat) : Prop := ∀ s v C, S.Settled need g s → S.Confirms v s C →
  (∀ s' > s, S.AllVoteFor s' C) ∧ (∀ s' > s, ∀ w ∈ S.awake s', S.Confirms w s' C) ∧
    ∀ s' v' C', S.Settled need g s' → S.Confirms v' s' C' → OneChain C C'

/-- **Progress** from a first good slot `g`: the block of a led slot is confirmed in it by every
awake node. -/
def LiveAt (need g : Nat) : Prop := ∀ s b, S.Settled need g s → S.led (s + 1) b →
  ∀ v ∈ S.awake (s + 1), S.Confirms v (s + 1) b

/-- Safety, also for recovery after a bad start. -/
def Safe (need : Nat) : Prop := ∀ g, S.SafeAt need g

/-- Progress, also after a bad start. -/
def Live (need : Nat) : Prop := ∀ g, S.LiveAt need g

/-- **An outage** in the slots strictly between `m` and `e`, at most `hold - 1` of them. Whoever
votes from slot `m + 1` to slot `e` was awake in the `span + 1` slots up to `m`. -/
structure Outage (span hold m e : Nat) : Prop where
  before : ∀ i ≤ m, S.good i
  after : ∀ i, e ≤ i → S.good i
  short : m < e ∧ e ≤ m + hold
  stayed : ∀ s, m < s → s ≤ e → ∀ v ∈ S.voters s, ∀ i, m ≤ i + span → i ≤ m → v ∈ S.awake i

/-- **The output survives an outage.** What a node confirmed `span + 1` slots before it is voted for
in all later slots, confirmed by every awake node from slot `e` on, and not contradicted in the
outage by a node that was awake before it. -/
def Survives (span hold : Nat) : Prop := ∀ m e v s C, S.Outage span hold m e → s + span + 1 ≤ m →
  S.Confirms v s C →
    (∀ s' > s, S.AllVoteFor s' C) ∧ (∀ s' ≥ e, ∀ w ∈ S.awake s', S.Confirms w s' C) ∧
      ∀ w, (∀ i, m ≤ i + span → i ≤ m → w ∈ S.awake i) → ∀ s', m < s' → s' < e →
        ∀ D, S.Confirms w s' D → OneChain C D

end Sys

end Consensus.Slate.Carry

end
