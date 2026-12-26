module
public import ConsensusLeanTest.Layers.Steps.Chain.Held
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

/-- **Fast locks**, as a rule that writes locks: on the highest block with half support in slot `j`,
unless this conflicts with a lock that the node holds. -/
def fastWriter (size : Nat → Set V → Nat) (committee : Nat → Set V) (c : Nat) : Writer V B :=
  ⟨c, fun n j held => {X | IsGreatest (HalfSupport size committee n j) X ∧
    ∀ Y ∈ held, OneChain X Y}⟩

/-- **Giving up locks**, for locks written by any rules. With the votes that it uses, a node moves
each lock back to the highest tolerated block, or to genesis if there is none. A lock is moved by
the votes of the slots after its last one. -/
def givingUp [OrderBot B] (size : Nat → Set V → Nat) (committee : Nat → Set V)
    (rules : Set (Writer V B)) : (Nat → Note V B) → Nat → Set B :=
  movingLocks rules fun n i => Tolerated size committee i (n i).used

end Consensus.Layers.Steps.Chain
end
