module
public import ConsensusLeanTest.Layers.Steps.Chain.Votes
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-! # Locks that move

A lock rule can also be given by what it writes: a lock on a block after a slot, which then binds
for some slots. Written this way, rules can be put together, and a node can move its locks back on
their chain, for any reason. A lock that has moved stays moved. -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- A rule that writes locks. -/
structure Writer (V B : Type) where
  /-- A lock written after slot `j` binds votes in slots `j + 2` to `j + life`. -/
  life : Nat
  /-- The blocks on which a node writes a lock after slot `j`, given what it wrote down and the
  blocks that bind it in slot `j + 1`. -/
  writes : (Nat → Note V B) → (j : Nat) → (held : Set B) → Set B

/-- **Slow locks**: the node's results in `k` slots in a row, the last one `j`, extend the block. -/
def slowWriter (k : Nat) : Writer V B :=
  ⟨k, fun n j _ => {X | k ≤ j + 1 ∧ ∀ i, j < i + k → i ≤ j → ∃ R, (n i).result = some R ∧ X ≤ R}⟩

open Classical in
/-- The highest block up to `X` that `stays`, or genesis if there is none. -/
noncomputable def highestUpTo (stays : B → Prop) (X : B) : B :=
  if h : ∃ C, IsGreatest {C | C ≤ X ∧ stays C} C then h.choose else ⊥

/-- Where a lock on `X` that was written after slot `j` is after the next `i` slots. With each slot
it moves back to the highest block that `stays`. -/
noncomputable def movedBy (stays : Nat → B → Prop) (j : Nat) (X : B) : (i : Nat) → B
  | 0 => X
  | i + 1 => highestUpTo (stays (j + 1 + i)) (movedBy stays j X i)

/-- **The locks that a node holds in slot `s`**, each a last slot and a block, if it writes locks by
these `rules`. A lock may stay on a block with slot `i` if `stays n i` holds of it. -/
noncomputable def heldBy (rules : Set (Writer V B)) (stays : (Nat → Note V B) → Nat → B → Prop)
    (n : Nat → Note V B) (s : Nat) : Set (Nat × B) :=
  {L | ∃ _ : L.1 + 2 ≤ s, ∃ w ∈ rules, s ≤ L.1 + w.life ∧
    ∃ X ∈ w.writes n L.1 {Y | ∃ j, (j, Y) ∈ heldBy rules stays n (L.1 + 1)},
      L.2 = movedBy (stays n) L.1 X (s - (L.1 + 1))}
termination_by s

/-- The blocks of these locks. -/
def movingLocks (rules : Set (Writer V B)) (stays : (Nat → Note V B) → Nat → B → Prop)
    (n : Nat → Note V B) (s : Nat) : Set B := {Y | ∃ j, (j, Y) ∈ heldBy rules stays n s}

end Consensus.Layers.Steps.Chain
end
