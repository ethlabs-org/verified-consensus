module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Heard

@[expose] public section

/-! # What the arguments need of each open part

One small group of laws for each part of a protocol of the voting family. A new way to count has to
meet `CountLaws`, a new kind of lock `KindLaws`, a new way to propose `ProposeLaws`, and nothing
else of the arguments in `Derive` changes. -/

namespace Consensus.Slate.Voting

open Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B]

/-- **Counting.** -/
structure CountLaws (c : Counting V B) : Prop where
  /-- Two majorities in one set of votes share a voter, whose vote extends both blocks. -/
  share : ∀ s (early early' all : Votes V B) C D, early ⊆ all → early' ⊆ all →
    c.Majority s early all C → c.Majority s early' all D → ∃ X, C ≤ X ∧ D ≤ X
  /-- A majority stays one when more support has come in time and fewer votes are heard. -/
  lift : ∀ s (early early' all all' : Votes V B) C, early ⊆ early' → all' ⊆ all →
    c.Majority s early all C → c.Majority s early' all' C
  /-- If those who support a block outnumber all others heard from, it has a majority. -/
  unanimous : ∀ s (A O : Set V) (early all : Votes V B) C, c.Outnumber s A O →
    heard all ⊆ A ∪ O → A ⊆ support early all C → c.Majority s early all C

/-- A majority for a block is one for every block below it. Needed where a node keeps only the
highest block with a majority. -/
def Counting.Downward (c : Counting V B) : Prop :=
  ∀ s (early all : Votes V B) C D, C ≤ D → c.Majority s early all D → c.Majority s early all C

/-- **A kind of lock**: a lock that binds at all rests on the result of the slot after which it was
written. -/
structure KindLaws (K : LockKind V B) : Prop where
  rests : ∀ r v j X, 2 ≤ K.life → K.writes r v j X → ∃ R, r.result v j = some R ∧ X ≤ R

/-- The kind writes a lock whenever `span` results in a row extend a block. -/
def LockKind.Complete (K : LockKind V B) (span : Nat) : Prop :=
  ∀ (r : Run V B) v m C, (∀ i, m < i + span → i ≤ m → ∃ R, r.result v i = some R ∧ C ≤ R) →
    span ≤ m + 1 → K.writes r v m C

/-- **Proposing.** -/
structure ProposeLaws (p : Proposing V B) : Prop where
  /-- A voter uses at least the votes it had after 3 delays, and none that it lacks after 5. -/
  viewLow : ∀ r v s, r.seen v s 3 ⊆ p.view r v s
  viewHigh : ∀ r v s, p.view r v s ⊆ r.seen v s 3 ∪ r.seen v s 5
  /-- A voter votes for its head, or for a proposal that it received and that sits on its head. -/
  cast : ∀ r s v H, p.casts r s v H → r.vote (s + 1) v = H ∨
    ∃ P ∈ r.received (s + 1) v, P.parent = H ∧ r.vote (s + 1) v = P.block

end Consensus.Slate.Voting

end
