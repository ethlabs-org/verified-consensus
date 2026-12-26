module
public import ConsensusLeanTest.Layers.Chain.Move

@[expose] public section

/-! # Giving up a lock

Before a node votes, it moves a lock back on its chain if too much of the committee has voted
against it. This is for locks of any rule. -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B]

/-- The validators that oppose `C`: a resolved vote of theirs conflicts with `C`, or they voted
twice. -/
def opponents (S : Look V B) (C : B) : Set V :=
  {v | (∃ X, (v, X) ∈ S.resolved ∧ ¬ OneChain X C) ∨ v ∈ votedTwice S.all}

/-- Less than half of the committee of slot `s` opposes `C`. -/
def Tolerated (size : Nat → Set V → Nat) (committee : Nat → Set V) (s : Nat) (S : Look V B)
    (C : B) : Prop :=
  2 * size s (opponents S C ∩ committee s) < size s (committee s)

/-- **Giving up locks**: with the votes that it uses, a node moves each lock back to the highest
tolerated block, or to genesis if there is none. -/
noncomputable def givingUp [OrderBot B] (size : Nat → Set V → Nat) (committee : Nat → Set V) :
    Nat → Look V B → Lock B → Lock B :=
  fun s S => Lock.backTo (Tolerated size committee s S)

end Consensus.Layers.Chain
end
