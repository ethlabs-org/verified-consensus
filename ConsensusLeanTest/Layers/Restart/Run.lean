module
public import ConsensusLeanTest.Layers.Chain.Run
public import ConsensusLeanTest.Layers.Node.Keeper

@[expose] public section

/-! # Nodes that sleep and restart

The available chain, in slots and without messages or clocks. A node no longer looks up all that it
ever wrote down. It holds what its lock keeper holds, and a restart leaves it only its locks, each
with its last slot. The votes and the results that it had are lost.

A run is a run of the chain (`Chain.Run`), of which a node knows only the votes of the slot before,
together with the restarts and the states of the keepers. -/

namespace Consensus.Layers.Restart

open Chain Node

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- What happens. -/
structure Run (P : Node.Parts V B) extends Chain.Run V B where
  /-- The nodes that restart in the slot: after their count of the slot before would have ended, and
  before that of this slot would. -/
  restarts : Nat → Set V
  /-- What the lock keeper of a node holds before the count of the slot. -/
  state : V → Nat → P.keeper.State

namespace Run

variable {P : Node.Parts V B} (r : Run P)

/-- The parts of the chain, with the locks that the keepers hold. A node that votes or proposes in
slot `s + 1` has not yet counted slot `s`. Votes only move locks, so a node holds what would bind it
without any votes. -/
def parts : Chain.Parts V B where
  toCount := byMajority P.size
  ballot := P.ballot
  binds _ v s votes := P.keeper.binds (r.state v s) s votes
  holds _ v s := P.keeper.binds (r.state v s) s ∅

/-- **The rules**: those of the chain, with the locks that the keeper holds, and the steps of the
keeper. -/
structure Follows : Prop where
  chain : r.toRun.Follows r.parts
  /-- A node takes part again from the first full slot after a restart. -/
  full : ∀ s, ∀ v ∈ r.restarts s, v ∉ r.awake s
  first : ∀ v, r.state v 0 = P.keeper.init
  /-- At the end of a full slot the keeper takes its step. -/
  counts : ∀ s, ∀ v ∈ r.awake s,
    r.state v (s + 1) = P.keeper.step (r.state v s) s (r.used P.ballot v s) (r.notes v s)
  restart : ∀ s, ∀ v ∈ r.restarts s, r.state v (s + 1) = P.keeper.restart (r.state v s)
  sleeps : ∀ s, ∀ v ∉ r.awake s, v ∉ r.restarts s → r.state v (s + 1) = r.state v s

/-- The outcome. A node confirms with the locks that it has after its count of the slot. -/
def outcome : Outcome V B where
  good := r.Good P.size
  onTime := r.OnTime P.size
  awake := r.awake
  voters := r.voters
  vote := r.vote
  confirms v s C := (∃ R, r.result v s = some R ∧ C ≤ R) ∧
    ∀ X ∈ P.keeper.binds (r.state v (s + 1)) s (r.used P.ballot v s), OneChain C X
  onlyLeader := r.OnlyLeader
  hasHead v s := ∀ votes, ∃ H, r.toRun.Head r.parts v s votes H

end Run

end Consensus.Layers.Restart
end
