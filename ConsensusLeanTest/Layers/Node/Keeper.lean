module
public import ConsensusLeanTest.Layers.Chain.Votes

@[expose] public section

/-! # A node's lock keeper -/

namespace Consensus.Layers.Node

open Chain

variable {V B : Type}

/-- **A lock keeper**: a small machine inside the node. It tells which blocks bind the node's vote.
At the end of the count of each slot it takes a step, with the votes that the node used and with
what it wrote down. -/
structure Keeper (V B : Type) where
  State : Type
  init : State
  /-- What binds the vote in slot `s + 1`, if the node uses these votes of slot `s`. -/
  binds : State → (s : Nat) → (votes : Votes V B) → Set B
  /-- The step for slot `j`. -/
  step : State → (j : Nat) → (used : Votes V B) → Note V B → State
  /-- What a restart leaves. -/
  restart : State → State
  restart_init : restart init = init
  restart_twice : ∀ st, restart (restart st) = restart st

/-- The three parts of a level. -/
structure Parts (V B : Type) where
  size : Nat → Set V → Nat
  keeper : Keeper V B
  ballot : Ballot V B

end Consensus.Layers.Node
end
