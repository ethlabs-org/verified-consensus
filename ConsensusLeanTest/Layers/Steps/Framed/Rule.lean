module
public import ConsensusLeanTest.Layers.Steps.Chain.Held
public import ConsensusLeanTest.Layers.Steps.Chain.Run
public import ConsensusLeanTest.Layers.Steps.Finality.Gadget

@[expose] public section

/-! # What finality does to the chain

In each slot, a node reads off the chains that it has a *frame*: the finalized block, and the blocks
that are allowed as a head. Frames can differ between nodes. -/

namespace Consensus.Layers.Steps.Framed

open Chain Finality

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- What finality tells a node. -/
structure Frame (B : Type) where
  final : B
  allowed : Set B

/-- **How a node reads its frame** off the chains `has`, each named by its last block. -/
structure Frame.Reads (Φ : Frame B) (f : Record V B) (has : Set B) : Prop where
  /-- Of the blocks that its chains finalized, the node takes one of the greatest height. -/
  final : (Φ.final = ⊥ ∧ ∀ b ∈ has, f.final b = none) ∨
    ∃ b ∈ has, ∃ h, f.final b = some (h, Φ.final) ∧ ∀ b' ∈ has, ∀ p, f.final b' = some p → p.1 ≤ h
  /-- A block from there on is allowed if it is on a chain that has got furthest. The finalized
  block is always allowed. -/
  allowed : ∀ C, C ∈ Φ.allowed ↔ C = Φ.final ∨ Φ.final ≤ C ∧
    ∃ b ∈ has, C ≤ b ∧ ∀ b' ∈ has, Φ.final ≤ b' → f.height b' ≤ f.height b

/-- A lock can stay on a block that is allowed, or that the finalized block extends. -/
def Frame.Fits (Φ : Frame B) (C : B) : Prop := C ∈ Φ.allowed ∨ C ≤ Φ.final

/-- **Counting by majority inside a frame.** The votes of slot `s` are counted and used in slot
`s + 1`, so the frame is the one of that slot.
* A node finds the finalized block, and what has a majority from there on. So its result is always
at or above the finalized block.
* The head is the highest allowed block that is a lock, or has a majority and is on one chain with
all locks. -/
def byMajorityIn (size : Nat → Set V → Nat) (Φ : V → Nat → Frame B) : Count V B where
  size := size
  finds v s early all := {C | C ≤ (Φ v (s + 1)).final ∨
    ∃ D, C ≤ D ∧ (Φ v (s + 1)).final ≤ D ∧ Majority size s early all D}
  heads v s locks votes := {H | H ∈ (Φ v (s + 1)).allowed ∧ (∀ X ∈ locks, X ≤ H) ∧
    (∀ C ∈ (Φ v (s + 1)).allowed, Majority size s votes votes C →
      (∀ X ∈ locks, OneChain C X) → C ≤ H) ∧ (H ∈ locks ∨ Majority size s votes votes H)}

/-- The node's own locks: slow locks, which move back to the highest block that fits the frame of
the slot. -/
noncomputable def ownLocks (k : Nat) (Φ : V → Nat → Frame B) (v : V) :
    (Nat → Note V B) → Nat → Set B :=
  movingLocks {slowWriter k} fun _ i => highestUpTo (Φ v (i + 1)).Fits

/-- **The locks**: the node's own, and the finalized block. -/
noncomputable def framedLocks (k : Nat) (Φ : V → Nat → Frame B) (v : V) (n : Nat → Note V B)
    (s : Nat) : Set B := insert (Φ v s).final (ownLocks k Φ v n s)

/-- A chain in the frames `Φ`, with slow locks. -/
noncomputable abbrev framed (size : Nat → Set V → Nat) (k : Nat) (Φ : V → Nat → Frame B)
    (b : Ballot V B) : Parts V B := ⟨byMajorityIn size Φ, framedLocks k Φ, b⟩

end Consensus.Layers.Steps.Framed
end
