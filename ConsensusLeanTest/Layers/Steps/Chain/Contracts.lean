module
public import ConsensusLeanTest.Layers.Steps.Chain.Run

@[expose] public section

/-! # What the proofs of the chain need to know of its parts

A reader of the claims does not need this file. It lists, for each part of a level, the facts that
the proofs use. A new way of counting, of locking or of proposing has to show these facts, and
nothing else, to get the claims. -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **Counting**: sizes add up. -/
structure Counts (size : Nat → Set V → Nat) : Prop where
  empty : ∀ s, size s ∅ = 0
  mono : ∀ s A A', A ⊆ A' → size s A ≤ size s A'
  union : ∀ s A A', size s (A ∪ A') + size s (A ∩ A') = size s A + size s A'

/-- **Locks, first contract.** Those held at one time are on one chain, and each rests on a result
of the node at most `life` slots ago. This is enough for safety and progress from a good start. -/
structure Locking (locks : (Nat → Note V B) → Nat → Set B) (life : Nat) : Prop where
  chain : ∀ n s, ∀ X ∈ locks n s, ∀ Y ∈ locks n s, OneChain X Y
  rests : ∀ n s, ∀ X ∈ locks n s, ∃ j, j + 2 ≤ s ∧ s ≤ j + life ∧
    ∃ R, (n j).result = some R ∧ X ≤ R

/-- **Second contract, for recovery.** A lock rests on results of `life` slots in a row. So it has
met every lock that somebody can still hold when it is written. -/
def Rooted (locks : (Nat → Note V B) → Nat → Set B) (life : Nat) : Prop :=
  ∀ n s, ∀ X ∈ locks n s, ∃ j, j + 2 ≤ s ∧ s ≤ j + life ∧ life ≤ j + 1 ∧
    ∀ i, j < i + life → i ≤ j → ∃ R, (n i).result = some R ∧ X ≤ R

/-- **Third contract, for outages.** After `k` results in a row that extend `C`, the last of them in
slot `m`, the node is locked on `C` until slot `m + life`. -/
def Arms (locks : (Nat → Note V B) → Nat → Set B) (k life : Nat) : Prop :=
  ∀ n m C, k ≤ m + 1 → (∀ i, m < i + k → i ≤ m → ∃ R, (n i).result = some R ∧ C ≤ R) →
    ∀ s, m + 2 ≤ s → s ≤ m + life → C ∈ locks n s

/-- **What nodes do with proposals**: a vote never goes below the head, and from a single proposal
the node takes the votes listed there. -/
structure Balloting (b : Ballot V B) : Prop where
  up : ∀ s v S H X, (∀ Q ∈ S, Q.parent < Q.block) → b.picks s v S H X → H ≤ X
  takes : ∀ s v Q, b.takes s v {Q} = Q.votes

/-- Voters with the proposer's head vote for its proposal, if it is the only one. -/
def Ballot.Smooth (b : Ballot V B) (s : Nat) : Prop :=
  ∀ p v H Q X, b.builds s p H Q.parent → b.picks s v {Q} H X → X = Q.block

namespace Run

variable (r : Run V B) (P : Parts V B)

/-- **What counting gives on a run.** All other proofs use these four facts and no numbers. -/
structure Counted : Prop where
  /-- Two majorities in one set of votes are on one chain. -/
  one : ∀ s S (C D : B), Majority P.size s S S C → Majority P.size s S S D → OneChain C D
  /-- In a good slot, a block that all voters support has a majority in every later view. -/
  all : ∀ s C, r.Good P.size s → (r.outcome P).AllVoteFor s C → ∀ v ∈ r.awake s, ∀ w d S,
    r.seen v s 2 ⊆ S → S ⊆ r.seen w s d → Majority P.size s S S C
  /-- In a good slot, such a block is in every result. -/
  found : ∀ s C, r.Good P.size s → (r.outcome P).AllVoteFor s C → ∀ v ∈ r.awake s,
    ∃ R, r.result v s = some R ∧ C ≤ R
  /-- In a good slot, what one node found has a majority for every voter of the next slot. -/
  passed : ∀ s v R C, r.Good P.size s → r.result v s = some R → C ≤ R → ∀ w ∈ r.awake s,
    Majority P.size s (r.view P.ballot w s) (r.view P.ballot w s) C

/-- **Fourth contract, for outages, on one run.** It is about any lock rule, also if it is only a
part of the one that `P` uses, and `hold` is how long its locks bind. A lock that was written in
slot `j` during or after an outage cannot conflict with what all voters voted for in some slot from
`m` to `j`. -/
def Backed (locks : (Nat → Note V B) → Nat → Set B) (k hold life : Nat) : Prop :=
  ∀ m e, (r.outcome P).Outage k life m e → ∀ v s, ∀ X ∈ locks (r.notes P.ballot v) s,
    ∃ j, j + 2 ≤ s ∧ s ≤ j + hold ∧ (∃ R, r.result v j = some R ∧ X ≤ R) ∧
      (m < j → ∃ i, m ≤ i ∧ i ≤ j ∧ ∀ C, (r.outcome P).AllVoteFor i C → OneChain C X)

/-- **Third contract, on one run.** As `Arms`, but the lock need stay only while all voters vote for
extensions of `C`. This is what the claims about outages use. -/
def Armed (k life : Nat) : Prop := ∀ v m C, k ≤ m + 1 →
  (∀ i, m < i + k → i ≤ m → ∃ R, r.result v i = some R ∧ C ≤ R) → ∀ s, m + 2 ≤ s → s ≤ m + life →
    (∀ i, m < i → i < s → (r.outcome P).AllVoteFor i C) → C ∈ r.locks P v s

/-- `Live`, for the slots in which voters go along with a proposer that has their head. -/
def LiveIfSmooth (life g : Nat) : Prop :=
  ∀ s p Q, (r.outcome P).Settled life g s → r.OnlyLeader s p Q → P.ballot.Smooth (s + 1) →
    ∀ v ∈ r.awake (s + 1), r.Confirms P v (s + 1) Q.block

end Run

end Consensus.Layers.Steps.Chain
end
