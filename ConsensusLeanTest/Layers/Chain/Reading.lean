module
public import ConsensusLeanTest.Layers.Chain.Run

@[expose] public section

/-! # What the proofs of the chain need to know of results and heads

A reader of the claims does not need this file. A level may find results and heads in its own way.
The proofs use only what is here, so a new way is ready when it has a reading.

That two nodes find the same head is not part of a reading. It depends on how the parts of a level
work together (`Reading.HeadsAgree`), and only progress needs it. -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

namespace Run

variable (r : Run V B) (P : Parts V B)

/-- Nobody was locked against `C` in a slot before `s`. -/
def Uncontested (s : Nat) (C : B) : Prop := ∀ u, ∀ t < s, ∀ X ∈ r.locks P u t, OneChain C X

/-- **A reading of the results and heads of a run.** Two things can set them apart from the highest
block with a majority. A node takes no result and no head below its `floor`, which may have no
majority. And a block with a majority is sure to count only if it is `clear`. Both come from locks
of *earlier* slots, of any node. So the proofs can go slot by slot: the locks before slot `s` say
what is clear in slot `s`, and this decides the votes and locks of slot `s`.

For votes of slot `s`, the floor and what is clear are those of slot `s + 1`. -/
structure Reading where
  floor : V → Nat → B
  clear : Nat → B → Prop
  /-- The floor is part of an earlier lock. -/
  fromLock : ∀ v s, floor v s = ⊥ ∨ ∃ u, ∃ t < s, ∃ X ∈ r.locks P u t, floor v s ≤ X
  /-- What nobody was locked against is clear. -/
  isClear : ∀ s C, r.Uncontested P s C → clear s C
  /-- What a result extends has a majority, or lies below the floor. -/
  sound : ∀ v s R C, r.result v s = some R → C ≤ R →
    Majority P.size s (r.seen v s 2) (r.seen v s 6) C ∨ C ≤ floor v (s + 1)
  /-- A result extends every clear block with a majority. -/
  complete : ∀ s, ∀ v ∈ r.awake s, ∀ C, Majority P.size s (r.seen v s 2) (r.seen v s 6) C →
    clear (s + 1) C → ∃ R, r.result v s = some R ∧ C ≤ R
  /-- A head extends the locks that the node has, whatever they are. -/
  aboveLocks : ∀ v s L votes, ∀ H ∈ P.heads v s L votes, ∀ X ∈ L, X ≤ H
  /-- A head extends every clear block that has a majority and fits the locks. -/
  reaches : ∀ s, ∀ v ∈ r.awake s, let votes := r.view P.ballot v s
    ∀ L, ∀ H ∈ P.heads v s L votes, ∀ C, Majority P.size s votes votes C →
      (∀ X ∈ L, OneChain C X) → clear (s + 1) C → C ≤ H

/-- **Nothing sets results and heads apart.** Recovery needs this: there an old lock that has
expired must not matter any more. -/
structure Reading.Plain {r : Run V B} {P : Parts V B} (q : r.Reading P) : Prop where
  floor : ∀ v s, q.floor v s = ⊥
  clear : ∀ s C, q.clear s C

/-- **Heads agree** in slot `s + 1`: a proposer `p` and a voter `w` find the same head if their
votes count the same. This is owed only if the votes of all voters are among them, a majority of
them is behind all locks and both floors, and every block with a majority is clear. The chain gives
this in a good slot. The rest is for a level to show: nodes may know different blocks, or have
different limits. -/
def Reading.HeadsAgree {r : Run V B} {P : Parts V B} (q : r.Reading P) (s : Nat) : Prop :=
  ∀ p ∈ r.awake s, ∀ w ∈ r.awake s, let votes := r.seen p s 4
    Alike votes (r.view P.ballot w s) → (∀ x ∈ r.voters s, (x, r.vote s x) ∈ votes) →
    let Has := Majority P.size s votes votes
    Has (q.floor p (s + 1)) → Has (q.floor w (s + 1)) → (∀ C, Has C → q.clear (s + 1) C) →
      ∀ L L' : Set B, (∀ X ∈ L, Has X) → (∀ X ∈ L', Has X) →
        ∀ H ∈ P.heads p s L votes, ∀ H' ∈ P.heads w s L' (r.view P.ballot w s), H = H'

/-- **All earlier locks are followed**: every lock that anybody held up to slot `s + 1` is extended
by all votes of slot `s`. From a good start the chain gives this for every slot. Where finality
limits the chain, this is why heads agree. -/
def LocksFollowed (s : Nat) : Prop := ∀ u, ∀ t ≤ s + 1, ∀ X ∈ r.locks P u t,
  (r.outcome P).AllVoteFor s X

end Run

end Consensus.Layers.Chain
end
