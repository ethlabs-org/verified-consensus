module
public import ConsensusLeanTest.Layers.Chain.Votes

@[expose] public section

/-! # Finality

Finality uses no clock and no network assumption. A chain, named by its last block, goes through
heights 1, 2, 3, and so on. Validators vote to leave a height with a block, and to finalize it. When
the votes for a block are enough is left open (`enough`).

Today there are two kinds of votes to leave a height: target votes and timeouts. Both name the block
with which the chain entered the height, and a height is left only with enough of them together, so
both count as `leaving` here. Left out is what sets them apart: only target votes can justify a
block, and a height that justifies nothing is left only after some time. -/

namespace Consensus.Layers.Finality

open Chain

variable {V B : Type} [PartialOrder B]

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

namespace Record

variable (f : Record V B) (enough : B → Set V → Prop)

/-- Enough validators voted for the pair. -/
def Passed (votes : Set (V × Nat × B)) (p : Nat × B) : Prop := enough p.2 {v | (v, p) ∈ votes}

/-- **The rules of finality.** -/
structure Rules : Prop where
  tree : Tree B
  /-- A chain leaves a height only with enough votes for one of its blocks of this height. -/
  leave : ∀ b h, 1 ≤ h → h < f.height b →
    ∃ T ≤ b, f.height T = h ∧ Passed enough (f.leaving b) (h, T)
  /-- A chain finalizes one of its blocks at a height that it has left, with enough votes to leave
  the height with that block, and enough to finalize it. -/
  finalize : ∀ b h T, f.final b = some (h, T) → 1 ≤ h ∧ h < f.height b ∧ T ≤ b ∧
    Passed enough (f.leaving b) (h, T) ∧ Passed enough (f.finalizing b) (h, T)

/-- **The offence**: a vote to finalize a block at a height, and one to leave that height with
another block. Honest validators never do this. -/
def Offends (v : V) : Prop :=
  ∃ b b' h T T', T ≠ T' ∧ (v, h, T) ∈ f.finalizing b ∧ (v, h, T') ∈ f.leaving b'

/-- Two finalized blocks are not on one chain. -/
def Conflict : Prop :=
  ∃ b b' p p', f.final b = some p ∧ f.final b' = some p' ∧ ¬ OneChain p.2 p'.2

/-- **Honest validators vote to leave a height only with blocks they are locked on.** `locks v s`
are the blocks that bind the vote of `v` in slot `s` of the available chain. A chain does not record
the slot in which `v` signed. -/
def FromLocks (locks : V → Nat → Set B) (honest : Set V) : Prop :=
  ∀ b h T, ∀ v ∈ honest, (v, h, T) ∈ f.leaving b → ∃ s, T ∈ locks v s

/-- Every finalized block is on one chain with `C`. -/
def StaysWith (C : B) : Prop := ∀ b p, f.final b = some p → OneChain C p.2

end Record

end Consensus.Layers.Finality
end
