module
public import ConsensusLeanTest.Layers.Restart.Run

@[expose] public section

/-! # The step from nodes that restart to the paper level

The run of the chain is a part of the run here. What is left is the locks: `Keeper.Keeps` says when
a lock keeper knows the same locks as a rule of the paper level. This is about the keeper alone. -/

namespace Consensus.Layers.Node

open Chain

variable {V B : Type}

/-- What a node does in a slot, as far as its lock keeper is concerned. -/
inductive Turn | counts | restarts | sleeps

/-- The state of a keeper after the slots before `i`. -/
def Keeper.after (K : Keeper V B) (n : Nat → Note V B) (used : Nat → Look V B)
    (turn : Nat → Turn) : Nat → K.State
  | 0 => K.init
  | i + 1 => match turn i with
    | .counts => K.step (K.after n used turn i) i (used i) (n i)
    | .restarts => K.restart (K.after n used turn i)
    | .sleeps => K.after n used turn i

/-- **A keeper keeps these locks**: when a node votes in slot `s + 1`, its keeper has been through
the slots before `s`, and then knows exactly the blocks that bind the node. After one more slot,
when the node confirms, it still does. -/
def Keeper.Keeps (K : Keeper V B) (Λ : Locks V B) : Prop :=
  ∀ v n used turn, (∀ i, turn i ≠ .counts → (n i).result = none ∧
    (used i).all = ∅ ∧ (used i).resolved = ∅) → ∀ s,
    (∀ votes, K.binds (K.after n used turn s) s votes =
      Lock.block '' Λ.moved v s votes (Λ.held v n used s)) ∧
    K.binds (K.after n used turn (s + 1)) s (used s) =
      Lock.block '' Λ.left v s (used s) (Λ.held v n used s)

end Consensus.Layers.Node
end
