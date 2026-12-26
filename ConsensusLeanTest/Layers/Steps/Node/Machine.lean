module
public import ConsensusLeanTest.Layers.Steps.Chain.Votes
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-! # A node of the available chain, and a network of nodes

What a node holds, what it does with a message, and when it votes, proposes and confirms. It holds
the votes of the current and the last slot, each with the delay at which it arrived, the proposals
of the current slot, its last result, and its locks. Everything else it has forgotten.

Time is counted in message delays from 0, and a slot lasts 4. How votes are counted, how locks are
kept and what is done with proposals is left open (`Parts`). -/

namespace Consensus.Layers.Steps.Node

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **A lock keeper**: a small machine inside the node. At the end of the count of each slot it
takes a step with what the node wrote down, and it tells which blocks bind the node's vote in a
slot. -/
structure Keeper (V B : Type) where
  State : Type
  init : State
  /-- The step for slot `j`. -/
  step : State → (j : Nat) → Note V B → State
  binds : State → (s : Nat) → Set B

/-- The three parts of a level. -/
structure Parts (V B : Type) where
  size : Nat → Set V → Nat
  keeper : Keeper V B
  ballot : Ballot V B

/-- Messages. A vote names its slot, its sender and its block. -/
inductive Msg (V B : Type) where
  | vote (s : Nat) (x : V) (X : B)
  | proposal (s : Nat) (Q : Proposal V B)

/-- **What a node holds.** -/
structure State (P : Parts V B) where
  /-- The votes of the current slot, each with its delay after the slot's start. -/
  current : Set ((V × B) × Nat)
  /-- The votes of the last slot. -/
  last : Set ((V × B) × Nat)
  /-- The proposals received in the current slot. -/
  proposals : Set (Proposal V B)
  /-- The node has been awake since this time. -/
  since : Nat
  /-- What it found in the last slot that it counted. -/
  result : Option B
  /-- The votes of the last slot that it uses in the current one. -/
  used : Votes V B
  locks : P.keeper.State

/-- The votes that had arrived after `d` delays. -/
def by' (S : Set ((V × B) × Nat)) (d : Nat) : Votes V B := {x | ∃ a ≤ d, (x, a) ∈ S}

namespace State

variable {P : Parts V B} (n : State P)

/-- A slot starts: the votes of the slot before the last are dropped. -/
def turn : State P := { n with last := n.current, current := ∅, proposals := ∅ }

/-- The messages `M` arrive in slot `s`, `d` delays after its start. Votes of older slots are
ignored. -/
def hear (s d : Nat) (M : Set (Msg V B)) : State P :=
  { n with
    current := n.current ∪ {y | .vote s y.1.1 y.1.2 ∈ M ∧ y.2 = d}
    last := n.last ∪ {y | ∃ s', s = s' + 1 ∧ .vote s' y.1.1 y.1.2 ∈ M ∧ y.2 = d + 4}
    proposals := n.proposals ∪ {Q | .proposal s Q ∈ M} }

open Classical in
/-- **The result** of the last slot, `j`: the highest block with a majority. Support must have come
within 2 delays, and all votes heard within 6 count. -/
noncomputable def note (j : Nat) : Note V B :=
  let found := {C | Majority P.size j (by' n.last 2) (by' n.last 6) C}
  ⟨by' n.last 2, by' n.last 6, if h : ∃ R, IsGreatest found R then some h.choose else none,
    n.used⟩

/-- The node ends the count of slot `j`: it keeps the result, and the lock keeper takes a step. -/
noncomputable def count (j : Nat) : State P :=
  { n with result := (n.note j).result, locks := P.keeper.step n.locks j (n.note j) }

/-- The node wakes up at time `t`. It has nothing but its locks. -/
def wake (t : Nat) : State P := ⟨∅, ∅, ∅, t, none, ∅, n.locks⟩

/-- The votes of slot `s` that node `v` uses in slot `s + 1`: those that it had after 3 delays, and
those that it takes from a proposal and has by now. -/
def view (v : V) (s : Nat) : Votes V B :=
  by' n.last 3 ∪ (by' n.last 5 ∩ P.ballot.takes (s + 1) v n.proposals)

/-- **What a node does at time `t`** when the messages `M` arrive: at the start of a slot it turns
to it. One delay later it settles which votes of the slot before it uses. Another delay later it
counts the slot before, if it was awake since that slot began. -/
noncomputable def act (v : V) (t : Nat) (M : Set (Msg V B)) : State P :=
  let n := if t % 4 = 0 then n.turn else n
  let n := n.hear (t / 4) (t % 4) M
  let n := if t % 4 = 1 then { n with used := n.view v (t / 4 - 1) } else n
  if t % 4 = 2 ∧ 1 ≤ t / 4 ∧ n.since ≤ 4 * (t / 4 - 1) then n.count (t / 4 - 1) else n

/-- **Voting**, one delay into slot `s + 1`: from the head that its locks and its view give. -/
def MayVote (v : V) (s : Nat) (X : B) : Prop :=
  ∃ H, IsHead P.size (P.keeper.binds n.locks (s + 1)) s (n.view v s) H ∧
    P.ballot.picks (s + 1) v n.proposals H X

/-- **Proposing**, at the start of slot `s + 1`: on the head, with all votes of slot `s` that the
node has. -/
def MayPropose (v : V) (s : Nat) (Q : Proposal V B) : Prop :=
  Q.votes = by' n.last 4 ∧ Q.parent < Q.block ∧
    ∃ H, IsHead P.size (P.keeper.binds n.locks (s + 1)) s Q.votes H ∧
      P.ballot.builds (s + 1) v H Q.parent

/-- **Confirming**, after the count of slot `s`: what the result extends and no lock is against. -/
def Confirms (s : Nat) (C : B) : Prop :=
  (∃ R, n.result = some R ∧ C ≤ R) ∧ ∀ X ∈ P.keeper.binds n.locks (s + 1), OneChain C X

end State

end Consensus.Layers.Steps.Node
end
