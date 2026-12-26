module
public import ConsensusLeanTest.Layers.Node.Machine
public import ConsensusLeanTest.Layers.Chain.Claims

@[expose] public section

/-! # A run of the nodes

The network decides which messages reach which node at which time. In a good slot everything that an
honest node sends or has arrives everywhere within one delay. In the other slots nothing need
arrive. -/

namespace Consensus.Layers.Node

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- What happens. -/
structure Run (P : Parts V B) where
  /-- The node is honest and awake at the time. -/
  up : V → Nat → Prop
  /-- The committee members of the slot that vote as the protocol says. -/
  voters : Nat → Set V
  /-- The other members that may vote. -/
  others : Nat → Set V
  vote : Nat → V → B
  /-- The slot's honest and awake proposers, with their proposals. -/
  leaders : Nat → Set (V × Proposal V B)
  /-- **The network**: the messages that reach a node at a time. -/
  arrives : V → Nat → Set (Msg V B)
  /-- What a node holds, after what it did at the time. -/
  state : V → Nat → State P

namespace Run

variable {P : Parts V B} (r : Run P)

/-- The nodes that are up from the start of the slot until it is counted. -/
def awake (s : Nat) : Set V := {v | ∀ t, 4 * s ≤ t → t ≤ 4 * s + 6 → r.up v t}

/-- **The rules.** -/
structure Follows : Prop where
  tree : Tree B
  /-- A node starts with nothing. -/
  first : ∀ v, r.state v 0 =
    (State.wake ⟨∅, ∅, ∅, 0, none, full ∅ 0, P.keeper.init⟩ 0).act v 0 (r.arrives v 0)
  /-- **The steps.** -/
  next : ∀ v t, r.up v t → r.up v (t + 1) →
    r.state v (t + 1) = (r.state v t).act v (t + 1) (r.arrives v (t + 1))
  wakes : ∀ v t, ¬ r.up v t → r.up v (t + 1) →
    r.state v (t + 1) = ((r.state v t).wake (t + 1)).act v (t + 1) (r.arrives v (t + 1))
  sleeps : ∀ v t, ¬ r.up v (t + 1) → r.state v (t + 1) = r.state v t
  /-- Only members vote, and signatures are not forged. -/
  genuine : ∀ v t s x X, .vote s x X ∈ r.arrives v t →
    (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)
  /-- A proposal is a new block on its parent. Every node has every block, so the votes that it
  lists are resolved. -/
  onParent : ∀ v t s Q, .proposal s Q ∈ r.arrives v t → Q.parent < Q.block ∧
    Q.votes.resolved = Q.votes.all
  start : ∀ v ∈ r.voters 0, r.vote 0 v = ⊥
  /-- A voter was up since the start of the slot before, and votes from what it holds. -/
  votes : ∀ s, ∀ v ∈ r.voters (s + 1), v ∈ r.awake s ∧
    (r.state v (4 * (s + 1) + 1)).MayVote v s (r.vote (s + 1) v)
  proposes : ∀ s p Q, (p, Q) ∈ r.leaders (s + 1) → p ∈ r.awake s ∧
    (r.state p (4 * (s + 1))).MayPropose p s Q

/-- The votes of slot `s` that have reached node `v` by time `t`. -/
def got (v : V) (s t : Nat) : Votes V B :=
  {x | ∃ t', 4 * s ≤ t' ∧ t' ≤ t ∧ .vote s x.1 x.2 ∈ r.arrives v t'}

/-- **A slot on time.** -/
structure OnTime (s : Nat) : Prop where
  /-- The votes of slot `s`, cast one delay into it, arrive within one delay. -/
  votes : ∀ x ∈ r.voters s, ∀ v ∈ r.awake s, ∃ t, 4 * s ≤ t ∧ t ≤ 4 * s + 2 ∧
    .vote s x (r.vote s x) ∈ r.arrives v t
  /-- The voters outnumber the others. -/
  majority : P.size s (r.others s) < P.size s (r.voters s)

/-- **A good slot**, from its votes to its count in the next slot. -/
structure Good (s : Nat) : Prop extends r.OnTime s where
  /-- Nodes pass on votes: what one has, all have a delay later, or two other votes of the same
  sender. -/
  relay : ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, ∀ t, 4 * s + 2 ≤ t → t ≤ 4 * s + 5 →
    Backed (r.got v s t) (r.got w s (t + 1))
  /-- The proposals of slot `s + 1`, sent at its start, arrive within one delay. -/
  proposals : ∀ x ∈ r.leaders (s + 1), ∀ v ∈ r.awake s, ∃ t, 4 * (s + 1) ≤ t ∧ t ≤ 4 * (s + 1) + 1 ∧
    .proposal (s + 1) x.2 ∈ r.arrives v t

/-- The outcome. A node confirms in the state in which it has counted the slot. -/
def outcome : Outcome V B where
  good := r.Good
  onTime := r.OnTime
  awake := r.awake
  voters := r.voters
  vote := r.vote
  confirms v s C := v ∈ r.awake s ∧ (r.state v (4 * s + 6)).Confirms s C
  onlyLeader s p Q := r.leaders (s + 1) = {(p, Q)} ∧ ∀ v ∈ r.awake s, ∀ t Q', t ≤ 4 * (s + 1) + 1 →
    .proposal (s + 1) Q' ∈ r.arrives v t → Q' = Q
  hasHead v s := v ∈ r.awake s → ∀ votes : Look V B, votes.resolved ⊆ votes.all → ∃ H,
    IsHead P.size (P.keeper.binds (r.state v (4 * (s + 1) + 1)).locks s votes) s votes H

end Run

end Consensus.Layers.Node
end
