module
public import ConsensusLeanTest.Layers.Steps.Restart.Run

@[expose] public section

/-! # The step from nodes that restart to the paper level

The run of the chain is a part of the run here. What is left is the locks: `Keeper.Keeps` says when
a lock keeper knows the same locks as a rule of the paper level. This is about the keeper alone. -/

namespace Consensus.Layers.Steps.Node

open Chain

variable {V B : Type}

/-- What a node does in a slot, as far as its lock keeper is concerned. -/
inductive Turn | counts | restarts | sleeps

/-- The state of a keeper after the slots before `i`. -/
def Keeper.after (K : Keeper V B) (n : Nat → Note V B) (turn : Nat → Turn) : Nat → K.State
  | 0 => K.init
  | i + 1 => match turn i with
    | .counts => K.step (K.after n turn i) i (n i)
    | .restarts => K.restart (K.after n turn i)
    | .sleeps => K.after n turn i

/-- **A keeper keeps the locks of a rule**: for the vote in slot `s` it has been through the slots
before `s - 1`, and then knows exactly the locks that the rule gives. One more slot, which it has
been through when it confirms, does not change them. -/
def Keeper.Keeps (K : Keeper V B) (locks : (Nat → Note V B) → Nat → Set B) : Prop :=
  ∀ n turn, (∀ i, turn i ≠ .counts → (n i).result = none) →
    ∀ s i, s - 1 ≤ i → i ≤ s → K.binds (K.after n turn i) s = locks n s

end Consensus.Layers.Steps.Node
end
