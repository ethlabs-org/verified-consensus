module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Unit
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Slow
public import ConsensusLeanTest.Layers.BlankSlate.Voting.OneProposer
public import ConsensusLeanTest.Layers.BlankSlate.Finality.Fixed

@[expose] public section

/-! # D1. Finality and the chain limit each other

G3 with a frame. In each slot a node has a finalized block and a set of allowed blocks, which
finality determines and which can differ between nodes. Results lie at or above the finalized
block, the head is an allowed block, and a lock moves back to its highest ancestor that is allowed
or is not above the finalized block. In the other direction, honest validators vote to leave a
height only with blocks they are locked on, as in G3.

This is not a protocol of the voting family: its head, its result and its locks read the frame, and
`Voting/Rules` fixes all three. It is a member of the carrying family directly. Of `Voting` it uses
the run, the rules about what nodes see (`Run.Net`), and the parts `unit`, `slow` and `one`.

The claims assume four facts about the frame (`Framed`). Which of them finality gives, and which
are assumptions on the run, is said at each. -/

namespace Consensus.Slate.D1

open Consensus.Slate.Voting Consensus.Slate.Finality Consensus.Slate.Carry

variable {V B : Type}

/-- **An execution**: a run of the chain, a record of finality, the frame of each node in each slot,
and where each lock stands. -/
structure Exec (V B : Type) where
  run : Run V B
  record : Record V B
  /-- The finalized block of a node in a slot. -/
  final : V → Nat → B
  /-- The blocks on which its head may stop. -/
  allowed : V → Nat → Set B
  /-- `stands v j s A`: in slot `s`, the lock that `v` wrote after slot `j` stands on `A`. -/
  stands : V → Nat → Nat → B → Prop

variable [PartialOrder B] [OrderBot B]

namespace Exec

variable (e : Exec V B) (k : Nat)

/-- A lock may stand on the block: it is allowed, or it is not above the finalized block. -/
def Passes (v : V) (s : Nat) (X : B) : Prop := X ∈ e.allowed v s ∨ ¬ e.final v s < X

/-- **The head** of node `v` for slot `s + 1`: an allowed block, above its locks, and above every
allowed block that has a majority and is on one chain with its locks. -/
structure Head (v : V) (s : Nat) (votes : Votes V B) (H : B) : Prop where
  allowed : H ∈ e.allowed v (s + 1)
  aboveLocks : ∀ X, e.run.locked v (s + 1) X → X ≤ H
  aboveMajorities : ∀ C, (unit : Counting V B).Majority s votes votes C → C ∈ e.allowed v (s + 1) →
    (∀ X, e.run.locked v (s + 1) X → OneChain C X) → C ≤ H

/-- **The rules.** -/
structure Follows (honest : Set V) : Prop extends Run.Net e.run where
  /-- Finality, and what the chain gives it, as in G3. -/
  finality : e.record.Rules fixed
  fromLocks : ∀ b h T, ∀ v ∈ honest, (v, h, T) ∈ e.record.leaving b → ∃ s, e.run.locked v s T
  /-- **The frame comes from finality**: the finalized block of a node is genesis or was finalized
  on some chain; it only moves up; and the allowed blocks are at or above it. -/
  finalized : ∀ v s, e.final v s = ⊥ ∨ ∃ b h, e.record.final b = some (h, e.final v s)
  finalGrows : ∀ v s, e.final v s ≤ e.final v (s + 1)
  allowedAbove : ∀ v s, ∀ X ∈ e.allowed v s, e.final v s ≤ X
  /-- **The result** is the highest block with a majority at or above the finalized block. -/
  results : ∀ s, ∀ v ∈ e.run.awake s, ∀ C,
    (∃ D, C ≤ D ∧ e.final v s ≤ D ∧
      (unit : Counting V B).Majority s (e.run.seen v s 2) (e.run.seen v s 6) D) ↔
    ∃ R, e.run.result v s = some R ∧ C ≤ R
  asleep : ∀ s, ∀ v ∉ e.run.awake s, e.run.result v s = none
  /-- **A lock is written** as a slow lock, on the highest block below `k` results in a row. -/
  written : ∀ v j A, e.stands v j (j + 1) A ↔ (slow k : LockKind V B).writes e.run v j A ∧
    ∀ D, (slow k : LockKind V B).writes e.run v j D → D ≤ A
  /-- **A lock moves back**, slot by slot, to its highest ancestor that passes. -/
  moves : ∀ v j s A, j < s → (e.stands v j (s + 1) A ↔ ∃ A₀, e.stands v j s A₀ ∧ A ≤ A₀ ∧
    e.Passes v (s + 1) A ∧ ∀ D, D ≤ A₀ → e.Passes v (s + 1) D → D ≤ A)
  /-- A node holds what is below a lock that it wrote, where the lock stands now. -/
  locks : ∀ v s X, e.run.locked v s X ↔ ∃ j A, j + 2 ≤ s ∧ s ≤ j + k ∧ e.stands v j s A ∧ X ≤ A
  votes : ∀ s, ∀ v ∈ e.run.voters (s + 1), ∃ H, e.Head v s (one.view e.run v s) H ∧
    one.casts e.run s v H
  proposes : ∀ s q P, (q, P) ∈ e.run.leaders (s + 1) → q ∈ e.run.awake s ∧
    P.votes = e.run.seen q s 4 ∧ e.Head q s P.votes P.parent
  proposers : (one : Proposing V B).allowed e.run

/-- What the arguments of the carrying family read. A lock is written as a slow lock. -/
def sys : Sys V B := e.run.sys unit [slow k] one

/-! ## What the chain needs of the frame -/

/-- **The finalized block is voted for**: in a good slot, every voter votes for an extension of the
finalized block of every awake node. Finality gives this, with an honest third and a chain that was
safe so far: a finalized block was locked by an honest validator, and locks are voted for. It is
assumed here, because that argument runs slot by slot through the safety proof itself. -/
def FinalVoted : Prop := ∀ s, e.run.Good unit s → ∀ v ∈ e.run.awake s, ∀ x ∈ e.run.voters s,
  e.final v s ≤ e.run.vote s x

/-- **What was found is allowed**: every block below a result of a good slot is allowed for every
voter of the next slot. An assumption on the run: the voter has the blocks, and its frame has not
left them. -/
def FoundAllowed : Prop := ∀ s, e.run.Good unit s → ∀ u R C, e.run.result u s = some R → C ≤ R →
  ∀ v ∈ e.run.voters (s + 1), C ∈ e.allowed v (s + 1)

/-- **A block that all voters vote for stays allowed** where a lock on it stands. An assumption on
the run for the outage, in which nothing is delivered in time. -/
def VotedPasses : Prop := ∀ v m C, (slow k : LockKind V B).writes e.run v m C → ∀ s,
  (∀ t, m < t → t < s → (e.sys k).AllVoteFor t C) → ∀ t, m < t → t ≤ s → e.Passes v t C

/-- **Voters and the honest proposer have one frame** in a good slot. An assumption on the run:
what finality decided has reached all of them. -/
def SameFrame : Prop := ∀ s, e.run.Good unit s → ∀ q P, (q, P) ∈ e.run.leaders (s + 1) →
  ∀ v ∈ e.run.voters (s + 1), e.allowed v (s + 1) = e.allowed q (s + 1)

/-- The four facts. -/
structure Framed : Prop where
  finalVoted : e.FinalVoted
  foundAllowed : e.FoundAllowed
  votedPasses : e.VotedPasses k
  sameFrame : e.SameFrame

end Exec

/-! ## The claims: those of G3 -/

variable (V B)

/-- **Safety** of the chain, with recovery after a bad start. -/
def Safe (k : Nat) : Prop := ∀ (e : Exec V B) honest, e.Follows k honest → e.Framed k →
  (e.sys k).Safe (k + k)

/-- **Progress** of the chain. -/
def Live (k : Nat) : Prop := ∀ (e : Exec V B) honest, e.Follows k honest → e.Framed k →
  (e.sys k).Live (k + k)

/-- **The output of the chain survives an outage.** -/
def Survives (k : Nat) : Prop := ∀ (e : Exec V B) honest, e.Follows k honest → e.Framed k →
  (e.sys k).Survives k k

/-- **Accountable safety** of finality, on any network and with any number of faults. -/
def Accountable : Prop := ∀ f : Record V B, f.Rules fixed → f.Accountable fixed

/-- **Finality never leaves the confirmed chain**, also through an outage, if more than a third of
the validators are honest. -/
def Agrees (k : Nat) : Prop := ∀ (e : Exec V B) honest, e.Follows k honest → e.Framed k →
  3 * honestᶜ.ncard < 2 * Nat.card V → ∀ m o v s C, (e.sys k).Outage k k m o → s + k + 1 ≤ m →
    (e.sys k).Confirms v s C → ∀ b p, e.record.final b = some p → OneChain C p.2

end Consensus.Slate.D1

end
