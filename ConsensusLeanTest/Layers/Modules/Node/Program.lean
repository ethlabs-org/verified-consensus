module
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals
public import ConsensusLeanTest.Layers.Modules.Restart.Memory

@[expose] public section

/-! # The program of a node

What a node of a chain with votes and locks stores and does. Time is counted in message delays from
the start of the run, and a slot lasts 4: time `4 * s + d` is `d` delays into slot `s`. A node votes
1 delay into a slot, and takes the result of the slot before 2 delays into it. -/

namespace Consensus.Layers.Modules.Node

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- Messages: the vote of `u` in slot `s`, and a proposal for slot `s`. -/
inductive Msg (V B : Type) where
  | vote (u : V) (s : Nat) (X : B)
  | propose (s : Nat) (P : Proposal V B)

/-- A stored vote. `delay` says how long after the start of its slot it arrived. -/
structure Stored (V B : Type) where
  voter : V
  slot : Nat
  block : B
  delay : Nat

/-- What a node stores: its memory from slot to slot, and what it has of this slot and the last. -/
structure State (V B : Type) extends Memory B where
  /-- The time after its last step, and since when it has been awake without a break. -/
  next : Nat
  since : Nat
  /-- The votes of this slot and the last one, and the proposals of this slot. -/
  votes : Set (Stored V B)
  proposals : Set (Proposal V B)

noncomputable section

namespace State

variable (st : State V B)

/-- The stored votes of slot `s` that arrived within `d` delays. -/
def votesBy (s d : Nat) : Votes V B :=
  {x | ∃ y ∈ st.votes, y.slot = s ∧ y.delay ≤ d ∧ x = (y.voter, y.block)}

open Classical in
/-- The only proposal of the slot that arrived. -/
def proposal : Option (Proposal V B) :=
  if h : ∃ P, st.proposals = {P} then some h.choose else none

/-- **The head** in slot `s + 1`, given votes of slot `s`: the highest block that is a lock, or has
a majority and is on one chain with all locks. -/
def head (c : Code V B) (s : Nat) (votes : Votes V B) : B :=
  (highest fun H => st.Bound c (s + 1) H ∨ Majority (c.size s) votes votes H ∧
    ∀ X, st.Bound c (s + 1) X → OneChain H X).getD ⊥

/-- The head with which it votes in slot `s + 1`: from the votes that it had after 3 delays, and
those listed in the proposal that it has by now. -/
def votingHead (c : Code V B) (s : Nat) : B := st.head c s
  (st.votesBy s 3 ∪ (st.votesBy s 5 ∩ {x | ∃ P, st.proposal = some P ∧ x ∈ P.votes}))

open Classical in
/-- **Voting** in slot `s + 1`: for the proposal if it sits on the head, and else for the head. -/
def ballot (c : Code V B) (s : Nat) : B := match st.proposal with
  | some P => if P.parent = st.votingHead c s then P.block else st.votingHead c s
  | none => st.votingHead c s

/-- **Proposing** the block `X` in slot `s + 1`. -/
def propose (c : Code V B) (s : Nat) (X : B) : Proposal V B :=
  ⟨X, st.head c s (st.votesBy s 4), st.votesBy s 4⟩

/-- **The end of slot `j`**: take its result and record it. -/
def finish (c : Code V B) (j : Nat) : State V B :=
  { st with toMemory := st.record c j (highest (Majority (c.size j) (st.votesBy j 2)
    (st.votesBy j 6))) }

/-- A node that was not awake at the time before `n` has restarted: it has only its locks. -/
def wake (n : Nat) : State V B :=
  if st.next = n then st else ⟨st.restart, n, n, ∅, ∅⟩

/-- **One step** at time `n`, with the messages that arrive then. A node takes the result of a slot
only if it has been awake since the slot began. -/
def step (c : Code V B) (n : Nat) (inbox : Set (Msg V B)) : State V B :=
  let st := st.wake n
  let st : State V B := { st with
    next := n + 1
    votes := {x | n / 4 ≤ x.slot + 1 ∧ (x ∈ st.votes ∨
      .vote x.voter x.slot x.block ∈ inbox ∧ 4 * x.slot + x.delay = n)}
    proposals := {P | n % 4 ≠ 0 ∧ P ∈ st.proposals ∨ .propose (n / 4) P ∈ inbox} }
  if n % 4 = 2 ∧ 6 ≤ n ∧ st.since + 6 ≤ n then st.finish c (n / 4 - 1) else st

/-- **The output** after slot `s`: `C` is below its result and on one chain with the locks. -/
def Confirms (c : Code V B) (s : Nat) (C : B) : Prop :=
  (∃ R, st.result s = some R ∧ C ≤ R) ∧ ∀ X, st.Bound c (s + 1) X → OneChain C X

end State

/-- A node starts with nothing. -/
def start : State V B := ⟨⟨[], []⟩, 0, 0, ∅, ∅⟩

end

end Consensus.Layers.Modules.Node
end
