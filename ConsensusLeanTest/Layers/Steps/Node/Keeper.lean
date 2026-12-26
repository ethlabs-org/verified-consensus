module
public import ConsensusLeanTest.Layers.Steps.Chain.Votes

@[expose] public section

/-! # A node's lock keeper -/

namespace Consensus.Layers.Steps.Node

open Chain

variable {V B : Type}

/-- **A lock keeper**: a small machine inside the node. At the end of the count of each slot it
takes a step with what the node wrote down, and it tells which blocks bind the node's vote in a
slot. -/
structure Keeper (V B : Type) where
  State : Type
  init : State
  /-- The step for slot `j`. -/
  step : State → (j : Nat) → Note V B → State
  binds : State → (s : Nat) → Set B
  /-- What a restart leaves. -/
  restart : State → State
  restart_init : restart init = init
  restart_twice : ∀ st, restart (restart st) = restart st

/-- The three parts of a level. -/
structure Parts (V B : Type) where
  size : Nat → Set V → Nat
  keeper : Keeper V B
  ballot : Ballot V B

end Consensus.Layers.Steps.Node
end
