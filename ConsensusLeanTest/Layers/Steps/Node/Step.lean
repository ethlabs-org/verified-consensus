module
public import ConsensusLeanTest.Layers.Steps.Chain.Run
public import ConsensusLeanTest.Layers.Steps.Node.Network

@[expose] public section

/-! # The step from nodes to the paper level

`Run.paper` reads a run of the chain off a run of the nodes, and `Keeper.Keeps` says when a lock
keeper knows the same locks as a rule of the paper level. The latter is about the keeper alone,
without a network. -/

namespace Consensus.Layers.Steps.Node

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B}

open Classical in
/-- **The run of the chain in a run of the nodes.** What a node has seen are the messages that
arrived while it was up, forgotten or not. -/
noncomputable def Run.paper (r : Run P) : Chain.Run V B where
  voters := r.voters
  others := r.others
  awake := r.awake
  vote := r.vote
  seen v s d := {x | ∃ t, 4 * s ≤ t ∧ t ≤ 4 * s + d ∧ r.up v t ∧ .vote s x.1 x.2 ∈ r.arrives v t}
  result v s := if v ∈ r.awake s then (r.state v (4 * s + 6)).result else none
  received s v := (r.state v (4 * s + 1)).proposals
  leaders := r.leaders

/-- The state of a keeper after the slots before `i`. It takes a step only in the slots `on`. -/
def Keeper.after (K : Keeper V B) (n : Nat → Note V B) (on : Nat → Bool) : Nat → K.State
  | 0 => K.init
  | i + 1 => if on i then K.step (K.after n on i) i (n i) else K.after n on i

/-- **A keeper keeps the locks of a rule**: for the vote in slot `s` it has taken the steps of the
slots before `s - 1`, and then knows exactly the locks that the rule gives. One more step, which it
has taken when it confirms, does not change them. -/
def Keeper.Keeps (K : Keeper V B) (locks : (Nat → Note V B) → Nat → Set B) : Prop :=
  ∀ n on, (∀ i, on i = false → (n i).result = none) →
    ∀ s i, s - 1 ≤ i → i ≤ s → K.binds (K.after n on i) s = locks n s

end Consensus.Layers.Steps.Node
end
