module
public import ConsensusLeanTest.Layers.Steps.FastLocks.Rule

@[expose] public section

/-! # Giving up a lock

Slow and fast locks, as in `FastLocks`. Before a node votes, it moves a lock back on its chain if
too much of the committee has voted against it. -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type} [PartialOrder B]

/-- The validators that oppose `C`: a vote of theirs conflicts with `C`, or they voted twice. -/
def opponents (votes : Votes V B) (C : B) : Set V :=
  {v | (∃ X, (v, X) ∈ votes ∧ ¬ OneChain X C) ∨ ∃ X Y, (v, X) ∈ votes ∧ (v, Y) ∈ votes ∧ X ≠ Y}

/-- Less than half of the committee of slot `s` opposes `C`. -/
def Tolerated (size : Nat → Set V → Nat) (committee : Nat → Set V) (s : Nat) (votes : Votes V B)
    (C : B) : Prop :=
  2 * size s (opponents votes C ∩ committee s) < size s (committee s)

variable [OrderBot B] (size : Nat → Set V → Nat) (committee : Nat → Set V)

open Classical in
/-- Where a lock on `X` moves when the node uses these votes of slot `s`: to the highest tolerated
block up to `X`, or to genesis if there is none. -/
noncomputable def moveBack (s : Nat) (votes : Votes V B) (X : B) : B :=
  if h : ∃ C, IsGreatest {C | C ≤ X ∧ Tolerated size committee s votes C} C then h.choose else ⊥

/-- Where a lock on `X` with last slot `j` is after the node has used the votes of the next `i`
slots. A lock that has moved stays moved. -/
noncomputable def movedTo (n : Nat → Note V B) (j : Nat) (X : B) : (i : Nat) → B
  | 0 => X
  | i + 1 => moveBack size committee (j + 1 + i) (n (j + 1 + i)).used (movedTo n j X i)

/-- **The locks that a node holds in slot `s`**, each a last slot `j` and a block. The lock was
written on some `X`, and has moved with the votes of the slots after `j` and before `s`.
* A slow lock rests on results of `k` slots in a row, and binds until slot `j + k`.
* A fast lock is on the highest block with half support in slot `j`, unless this conflicts with a
lock that the node held in slot `j + 1`. It binds until slot `j + c`. -/
def held (k c : Nat) (n : Nat → Note V B) (s : Nat) : Set (Nat × B) :=
  {L | ∃ X, ∃ _ : L.1 + 2 ≤ s, L.2 = movedTo size committee n L.1 X (s - (L.1 + 1)) ∧
    ((s ≤ L.1 + k ∧ k ≤ L.1 + 1 ∧
        ∀ i, L.1 < i + k → i ≤ L.1 → ∃ R, (n i).result = some R ∧ X ≤ R) ∨
      (s ≤ L.1 + c ∧ IsGreatest (HalfSupport size committee n L.1) X ∧
        ∀ L' ∈ held k c n (L.1 + 1), OneChain X L'.2))}
termination_by s

/-- The blocks that bind a node's vote. -/
def heldLocks (k c : Nat) (n : Nat → Note V B) (s : Nat) : Set B :=
  {Y | ∃ j, (j, Y) ∈ held size committee k c n s}

end Consensus.Layers.Steps.Chain
end
