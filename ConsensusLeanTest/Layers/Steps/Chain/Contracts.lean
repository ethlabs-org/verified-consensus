module
public import ConsensusLeanTest.Layers.Steps.Chain.Established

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
  someone : ∀ s, r.Good P.size s → (r.voters s).Nonempty
  /-- Two majorities in one set of votes are on one chain. -/
  one : ∀ s S (C D : B), Majority P.size s S S C → Majority P.size s S S D → OneChain C D
  /-- In a good slot, a block that all voters support has a majority in every later view. -/
  all : ∀ s C, r.Good P.size s → (r.outcome P).AllVoteFor s C → ∀ v ∈ r.awake s, ∀ w d E S,
    r.seen v s 2 ⊆ E → S ⊆ r.seen w s d → Majority P.size s E S C
  /-- In a good slot, a majority that one node counts at the end is one for every voter of the next
  slot. -/
  passed : ∀ s C, r.Good P.size s → ∀ v ∈ r.awake s,
    Majority P.size s (r.seen v s 2) (r.seen v s 6) C → ∀ w ∈ r.awake s,
      Majority P.size s (r.view P.ballot w s) (r.view P.ballot w s) C

/-- **What a node must make of the votes**, for results and for heads. -/
structure Chooses : Prop where
  /-- What a node finds has a majority, or is part of a lock. -/
  found : ∀ s, ∀ v ∈ r.awake s, ∀ C ∈ P.finds v s (r.seen v s 2) (r.seen v s 6),
    Majority P.size s (r.seen v s 2) (r.seen v s 6) C ∨ ∃ X ∈ r.locks P v (s + 1), C ≤ X
  /-- It finds every majority that fits its locks. -/
  finds : ∀ s, ∀ v ∈ r.awake s, ∀ C, Majority P.size s (r.seen v s 2) (r.seen v s 6) C →
    (∀ X ∈ r.locks P v (s + 1), OneChain C X) → C ∈ P.finds v s (r.seen v s 2) (r.seen v s 6)
  /-- A head extends all locks. -/
  aboveLocks : ∀ v s L S, ∀ H ∈ P.heads v s L S, ∀ X ∈ L, X ≤ H
  /-- A head extends every established block that has a majority and fits the locks. -/
  aboveMajorities : ∀ s, ∀ v ∈ r.awake s,
    ∀ H ∈ P.heads v s (r.locks P v (s + 1)) (r.view P.ballot v s), ∀ C, r.Established P s C →
      Majority P.size s (r.view P.ballot v s) (r.view P.ballot v s) C →
        (∀ X ∈ r.locks P v (s + 1), OneChain C X) → C ≤ H

/-- Whatever a node finds has a majority. Recovery uses this. -/
def Exact : Prop := ∀ s, ∀ v ∈ r.awake s, ∀ C ∈ P.finds v s (r.seen v s 2) (r.seen v s 6),
  Majority P.size s (r.seen v s 2) (r.seen v s 6) C

/-- **Heads agree** in slot `s + 1`: nodes that use the votes of a proposer have its head, once all
voters have voted for their locks. -/
def HeadsAgree (s : Nat) : Prop := ∀ p ∈ r.awake s, ∀ w ∈ r.awake s, ∀ L L' : Set B,
  (∀ X ∈ L, (r.outcome P).AllVoteFor s X) → (∀ X ∈ L', (r.outcome P).AllVoteFor s X) →
    ∀ H ∈ P.heads p s L (r.seen p s 4), ∀ H' ∈ P.heads w s L' (r.seen p s 4), H = H'

/-- **First contract for locks, on a run.** Each rests on a result, of this node or another one. -/
def Resting : Prop := ∀ v s n, (∀ i, (n i).result = r.result v i) → ∀ X ∈ P.locks v n s,
  X = ⊥ ∨ ∃ u j R, j + 2 ≤ s ∧ r.result u j = some R ∧ X ≤ R

/-- **Fourth contract, for outages, on one run.** It is about any lock rule, also if it is only a
part of the one that `P` uses. A lock that was written in slot `j` during or after an outage cannot
conflict with what all voters voted for in some slot from `m` to `j`, if the locks of that time do
not. -/
def Backed (locks : V → (Nat → Note V B) → Nat → Set B) (k life : Nat) : Prop :=
  ∀ m e, (r.outcome P).Outage k life m e → ∀ v s, ∀ X ∈ locks v (r.notes P.ballot v) s,
    X = ⊥ ∨ ∃ u j, j + 2 ≤ s ∧ (∃ R, r.result u j = some R ∧ X ≤ R) ∧
      (m < j → ∃ i, m ≤ i ∧ i ≤ j ∧ ∀ C, (r.outcome P).AllVoteFor i C →
        (∀ w, ∀ Y ∈ r.locks P w (i + 1), OneChain C Y) → OneChain C X)

/-- **Third contract, on one run.** As `Arms`, but the lock need stay only while `C` is established
and fits the locks of all nodes. This is what the claims about outages use. -/
def Armed (k life : Nat) : Prop := ∀ v m C, (∀ i, m ≤ i + k → i ≤ m → v ∈ r.awake i) →
  k ≤ m + 1 → (∀ i, m < i + k → i ≤ m → ∃ R, r.result v i = some R ∧ C ≤ R) →
    ∀ s, m + 2 ≤ s → s ≤ m + life → (∀ i, m ≤ i → i < s → r.Established P i C) →
      (∀ i, m < i → i < s → (r.outcome P).AllVoteFor i C) →
        (∀ w, ∀ t ≤ s, ∀ Y ∈ r.locks P w t, OneChain C Y) → C ∈ r.locks P v s

/-- `Live`, for the slots in which nodes have the same head, and voters go along with a proposer
that has theirs. -/
def LiveIfSmooth (life g : Nat) : Prop :=
  ∀ s p Q, (r.outcome P).Settled life g s → r.OnlyLeader s p Q → P.ballot.Smooth (s + 1) →
    r.HeadsAgree P s → ∀ v ∈ r.awake (s + 1), r.Confirms P v (s + 1) Q.block

end Run

end Consensus.Layers.Steps.Chain
end
