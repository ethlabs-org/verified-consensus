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
def Keeper.after (K : Keeper V B) (D : Diary V B) (turn : Nat → Turn) : Nat → K.State
  | 0 => K.init
  | i + 1 => match turn i with
    | .counts => K.step (K.after D turn i) i (D.used i) (D.notes i)
    | .restarts => K.restart (K.after D turn i)
    | .sleeps => K.after D turn i

/-- **A keeper keeps these locks**: when a node votes in slot `s + 1`, its keeper has been through
the slots before `s`, and then knows exactly the blocks that bind the node. After one more slot
that the node counts, when it confirms, it still does. -/
def Keeper.Keeps (K : Keeper V B) (Λ : Locks V B) : Prop :=
  ∀ v (D : Diary V B) turn, (∀ i, D.counts i ↔ turn i = .counts) → D.settles = D.counts →
    (∀ i, turn i ≠ .counts → (D.notes i).result = none) → ∀ s,
    (∀ votes, K.binds (K.after D turn s) s votes =
      Lock.block '' Λ.moved v s votes (Λ.held v D s)) ∧
    (D.counts s → K.binds (K.after D turn (s + 1)) s (D.used s) =
      Lock.block '' Λ.left v s (D.used s) (Λ.held v D s))

end Consensus.Layers.Node
end
