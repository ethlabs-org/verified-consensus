module
public import ConsensusLean.Init
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.BoundedOrder.Basic

@[expose] public section

/-! # Votes, heads and proposals

`B` is the type of blocks, `⊥` is genesis, and `a ≤ b` means that `b` extends `a`. -/

namespace Consensus.Layers.Chain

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

/-- The validators that voted for two blocks. -/
def votedTwice (votes : Votes V B) : Set V := {v | ∃ X Y, (v, X) ∈ votes ∧ (v, Y) ∈ votes ∧ X ≠ Y}

/-- **`S'` backs `S`**: it has each vote of `S`, or two votes that show that the sender voted twice.
A node keeps and passes on two votes of a validator and no third one, so nodes can promise each
other no more than this. It is enough, since who voted twice counts the same whichever two votes
show it. -/
def Backed (S S' : Votes V B) : Prop := ∀ x X, (x, X) ∈ S → (x, X) ∈ S' ∨ x ∈ votedTwice S'

/-- **What a node has of the votes of a slot when it acts.** A vote whose block the node lacks shows
who voted, and who voted twice. It supports nothing, since the node cannot tell what the block
extends. -/
structure Look (V B : Type) where
  all : Votes V B
  /-- The votes whose block the node has too. Only these support blocks. -/
  resolved : Votes V B
  /-- When the node acts. -/
  time : Nat

/-- A look of a node that has all blocks. -/
def full (S : Votes V B) (time : Nat) : Look V B := ⟨S, S, time⟩

/-- **Two looks count the same for the blocks `T`**: they have the same validators that voted twice,
the same votes of all others, and those of them for a block of `T` are resolved in both or in
neither. -/
def Alike (T : Set B) (S S' : Look V B) : Prop := votedTwice S.all = votedTwice S'.all ∧
  ∀ x ∉ votedTwice S.all, ∀ X, ((x, X) ∈ S.all ↔ (x, X) ∈ S'.all) ∧
    (X ∈ T → ((x, X) ∈ S.resolved ↔ (x, X) ∈ S'.resolved))

/-- The validators that support `C`: heard voting once only, in time, for an extension of `C`. -/
def support (early all : Votes V B) (C : B) : Set V :=
  {v | (∃ X, (v, X) ∈ early ∧ C ≤ X) ∧ ∀ X Y, (v, X) ∈ all → (v, Y) ∈ all → X = Y}

/-- More than half of the validators heard from support `C`. `size s A` says how much the validators
`A` count in slot `s`. -/
def Majority (size : Nat → Set V → Nat) (s : Nat) (early all : Votes V B) (C : B) : Prop :=
  size s (heard all) < 2 * size s (support early all C)

/-- **The head** of a node that is locked on `locks`, given votes of slot `s`: the highest block
that is a lock, or has a majority and is on one chain with all locks. -/
structure IsHead (size : Nat → Set V → Nat) (locks : Set B) (s : Nat) (S : Look V B) (H : B) :
    Prop where
  aboveLocks : ∀ X ∈ locks, X ≤ H
  aboveMajorities : ∀ C, Majority size s S.resolved S.all C → (∀ X ∈ locks, OneChain C X) → C ≤ H
  isOne : H = ⊥ ∨ H ∈ locks ∨ Majority size s S.resolved S.all H

/-- What a node writes down about a slot, 6 delays after its start: the votes that it had after 2
delays with their blocks, all votes it has heard, and the highest block that these confirm. -/
structure Note (V B : Type) where
  early : Votes V B
  all : Votes V B
  result : Option B

/-! ## Proposals -/

/-- What a proposer sends: its block, the block below it, and the votes of the slot before that it
has seen. -/
structure Proposal (V B : Type) where
  block : B
  parent : B
  votes : Look V B

/-- What nodes do with proposals. The number is the slot, and `V` the node. -/
structure Ballot (V B : Type) where
  /-- From which of the proposals it received, the node takes votes. -/
  takes : Nat → V → Set (Proposal V B) → Set (Proposal V B)
  /-- An honest proposer with this head may build on this block. -/
  builds : Nat → V → (head : B) → (parent : B) → Prop
  /-- A voter that received these proposals and has this head may vote for this block. -/
  picks : Nat → V → Set (Proposal V B) → (head : B) → (vote : B) → Prop

end Consensus.Layers.Chain
end
