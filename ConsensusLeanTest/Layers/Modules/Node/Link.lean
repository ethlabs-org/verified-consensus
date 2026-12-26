module
public import ConsensusLeanTest.Layers.Modules.Node.Run
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

@[expose] public section

/-! # A run of nodes, seen as a run of the chain

Definitions for the proofs. No reader of a level needs them. -/

namespace Consensus.Layers.Modules.Node

variable {V B : Type} [PartialOrder B] [OrderBot B] (c : Code V B) (r : Net V B)

/-- The kept ones among the results: those of the last `keep` slots up to `j`. -/
def Code.recent (f : Nat → Option B) (j i : Nat) : Option B :=
  if j < i + c.keep ∧ i ≤ j then f i else none

/-- The locks that the chain has for one stored lock: on its block and on all blocks below. -/
def Code.locksAfter (f : Nat → Option B) (j : Nat) : Set (Lock B) :=
  {L | ∃ Y, c.lock (c.recent f j) j = some Y ∧ L.block ≤ Y ∧ L.last = j + c.life}

/-- The code does what the design says. -/
structure Code.Implements (D : Design V B) : Prop where
  size : c.size = D.size
  locks : ∀ (q : Run V B) v j, D.locks q v j = c.locksAfter (q.result v) j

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
  locks v j := c.locksAfter (fun s => (r.state c v (4 * s + 6)).result s) j

/-- Its proposals. -/
def Net.proposals : Proposals V B where
  received s v := (r.state c v (4 * s + 1)).proposal
  leader s := (r.proposer s).map fun p => (p, r.proposal c (s - 1) p)

end

end Consensus.Layers.Modules.Node
end
