module
public import ConsensusLeanTest.Layers.BlankSlate.Carry.System
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Finality by two rounds of votes: the rules, with the quorum left open

A second family, which can be added to a protocol of the voting family without touching it.
Finality uses no clock and no network assumption. A chain, named by its last block, goes through
heights 1, 2, 3, and so on: it leaves a height with a block when enough validators voted for that,
and finalizes the block when enough voted for that too. One part is a parameter:

* `Quorums`: when the validators that voted are enough, and when a set of them is a third. -/

namespace Consensus.Slate.Finality

open Consensus.Slate.Carry

variable {V B : Type}

/-- What a chain records. A pair `(h, T)` is a height and a block. -/
structure Record (V B : Type) where
  /-- The height that the chain has reached. -/
  height : B → Nat
  /-- The pair that the chain has finalized last, if any. -/
  final : B → Option (Nat × B)
  /-- The votes on the chain to leave height `h` with block `T`. -/
  leaving : B → Set (V × Nat × B)
  /-- The votes on the chain to finalize block `T` at height `h`. -/
  finalizing : B → Set (V × Nat × B)

/-- **Who decides.** -/
structure Quorums (V B : Type) where
  /-- These validators are enough to decide a vote on the chain. -/
  enough : B → Set V → Prop
  /-- These validators are a third of those that one of the two chains counts with. -/
  third : B → B → Set V → Prop

variable [PartialOrder B] (q : Quorums V B) (f : Record V B)

omit [PartialOrder B] in
/-- Enough validators voted for the pair on the chain. -/
def Decided (b : B) (votes : Set (V × Nat × B)) (p : Nat × B) : Prop :=
  q.enough b {v | (v, p) ∈ votes}

namespace Record

/-- **The rules of finality.** -/
structure Rules : Prop where
  tree : ∀ a b d : B, a ≤ d → b ≤ d → OneChain a b
  /-- A chain leaves a height only with enough votes for one of its blocks. -/
  leave : ∀ b h, 1 ≤ h → h < f.height b → ∃ T ≤ b, Decided q b (f.leaving b) (h, T)
  /-- A chain finalizes one of its blocks at a height that it has left, with enough votes to leave
  the height with that block, and enough to finalize it. -/
  finalize : ∀ b h T, f.final b = some (h, T) → 1 ≤ h ∧ h < f.height b ∧ T ≤ b ∧
    Decided q b (f.leaving b) (h, T) ∧ Decided q b (f.finalizing b) (h, T)

/-- **The offence**: a vote to finalize a block at a height, and one to leave that height with
another block. Honest validators never do this. -/
def Offends (v : V) : Prop :=
  ∃ b b' h T T', T ≠ T' ∧ (v, h, T) ∈ f.finalizing b ∧ (v, h, T') ∈ f.leaving b'

/-- **Accountable safety**, on any network and with any number of faults: if two finalized blocks
are not on one chain, a third of the validators has committed the offence. -/
def Accountable : Prop := ∀ b b' p p', f.final b = some p → f.final b' = some p' →
  ¬ OneChain p.2 p'.2 → q.third b b' {v | f.Offends v}

end Record

/-- **What the argument needs of the quorums**: where one chain finalized at a height that the other
has left, any two sets that are enough on the two chains share a third. A larger set is a third
too, and the order of the chains does not matter. -/
structure QuorumLaws : Prop where
  cross : ∀ b b' h T, f.final b = some (h, T) → h < f.height b' → ∀ S S', q.enough b S →
    q.enough b' S' → q.third b b' (S ∩ S')
  mono : ∀ b b' S S', S ⊆ S' → q.third b b' S → q.third b b' S'
  symm : ∀ b b' S, q.third b b' S → q.third b' b S

end Consensus.Slate.Finality

end
