module
public import ConsensusLeanTest.Layers.Modules.Node.Run
public import ConsensusLeanTest.Layers.Modules.Restart.Run

@[expose] public section

/-! # A run of nodes, seen as a run of a chain whose nodes restart

Definitions for the proofs. No reader of a level needs them. -/

namespace Consensus.Layers.Modules.Node

variable {V B : Type} [PartialOrder B] [OrderBot B] (c : Code V B) (r : Net V B)

noncomputable section

/-- The run of the chain. -/
def Net.chain : Run V B where
  voters := r.voters
  others := r.others
  awake := r.awake
  vote := r.vote c
  seen v s d := (r.state c v (4 * s + min d 6)).votesBy s d
  listed s v := {x | ∃ P, (r.state c v (4 * s + 1)).proposal = some P ∧ x ∈ P.votes}
  head s v := (r.state c v (4 * s + 1)).votingHead c (s - 1)
  result v s := (r.state c v (4 * s + 6)).result s
  locks v j s := {X | (∃ Y, (j, Y) ∈ (memory c r.awake
    (fun v s => (r.state c v (4 * s + 6)).result s) v (s - 1)).locks ∧ X ≤ Y) ∧ s ≤ j + c.life}

/-- Its proposals. -/
def Net.proposals : Proposals V B where
  received s v := (r.state c v (4 * s + 1)).proposal
  leader s := (r.proposer s).map fun p => (p, r.proposal c (s - 1) p)

end

end Consensus.Layers.Modules.Node
end
