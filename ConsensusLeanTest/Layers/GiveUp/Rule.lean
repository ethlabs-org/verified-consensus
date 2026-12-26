module
public import ConsensusLeanTest.Layers.Chain.Move

@[expose] public section

/-! # Giving up a lock

Before a node votes, it moves a lock back on its chain if too much of the committee has voted
against it. This is for locks of any rule. -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B]

/-- The validators that oppose `C`: a vote of theirs conflicts with `C`, or they voted twice. -/
def opponents (votes : Votes V B) (C : B) : Set V :=
  {v | (∃ X, (v, X) ∈ votes ∧ ¬ OneChain X C) ∨ ∃ X Y, (v, X) ∈ votes ∧ (v, Y) ∈ votes ∧ X ≠ Y}

/-- Less than half of the committee of slot `s` opposes `C`. -/
def Tolerated (size : Nat → Set V → Nat) (committee : Nat → Set V) (s : Nat) (votes : Votes V B)
    (C : B) : Prop :=
  2 * size s (opponents votes C ∩ committee s) < size s (committee s)

/-- **Giving up locks**: with the votes that it uses, a node moves each lock back to the highest
tolerated block, or to genesis if there is none. -/
noncomputable def givingUp [OrderBot B] (size : Nat → Set V → Nat) (committee : Nat → Set V) :
    V → Nat → Votes V B → Lock B → Lock B :=
  fun _ s votes => Lock.backTo (Tolerated size committee s votes)

end Consensus.Layers.Chain
end
