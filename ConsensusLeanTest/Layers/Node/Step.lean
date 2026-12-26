module
public import ConsensusLeanTest.Layers.Node.Network
public import ConsensusLeanTest.Layers.Restart.Run

@[expose] public section

/-! # The step from nodes with messages to nodes that restart

`Run.slots` reads a run in slots off a run of the network. -/

namespace Consensus.Layers.Node

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B}

open Classical in
/-- **The run of the chain in a run of the nodes.** What a node has seen are the messages that
arrived while it was up, forgotten or not. It has all blocks, and votes 1 delay into a slot. -/
noncomputable def Run.paper (r : Run P) : Chain.Run V B where
  voters := r.voters
  others := r.others
  awake := r.awake
  settles := r.awake
  vote := r.vote
  seen v s d := {x | ∃ t, 4 * s ≤ t ∧ t ≤ 4 * s + d ∧ r.up v t ∧ .vote s x.1 x.2 ∈ r.arrives v t}
  has _ _ := Set.univ
  early _ := ∅
  result v s := if v ∈ r.awake s then (r.state v (4 * s + 6)).result else none
  received s v := (r.state v (4 * s + 1)).proposals
  leaders := r.leaders

/-- **The run in slots.** Slot `s` is counted at time `4 * s + 6`, and slot `s - 1` at time
`4 * s + 2`. A node restarts in the slot if it wakes up after the second and up to the first. -/
noncomputable def Run.slots (r : Run P) : Restart.Run P where
  toRun := r.paper
  restarts s := {v | ∃ t, 4 * s + 2 ≤ t ∧ t ≤ 4 * s + 5 ∧ ¬ r.up v t ∧ r.up v (t + 1)}
  state v s := (r.state v (4 * s + 2)).locks

end Consensus.Layers.Node
end
