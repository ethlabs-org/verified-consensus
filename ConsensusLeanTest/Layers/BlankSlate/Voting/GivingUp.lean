module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Fast

@[expose] public section

/-! # Locks: giving up a lock -/

namespace Consensus.Slate.Voting

open Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- The validators that oppose a block in a set of votes: those with a vote that conflicts with the
block, and those with two different votes. -/
def opposers (votes : Votes V B) (X : B) : Set V :=
  {x | (∃ Y, (x, Y) ∈ votes ∧ ¬ OneChain X Y) ∨ ∃ Y Z, (x, Y) ∈ votes ∧ (x, Z) ∈ votes ∧ Y ≠ Z}

/-- **A kind of lock that its holder gives up.** It is written as `K` and keeps the last slot of
`K`. Before it votes in slot `t + 1`, a node looks at the votes of slot `t` in its view, and a lock
written for a slot before `t` moves back to the highest block below it that less than half of the
committee of slot `t` opposes, or to genesis. A lock that has moved stays moved. So in slot `s` the
lock still binds `X` if `X` is genesis, or was opposed by less than half in every slot since. -/
def givingUp (c : Counting V B) (committee : Nat → Set V) (p : Proposing V B) (K : LockKind V B) :
    LockKind V B where
  writes := K.writes
  life := K.life
  binds r v j s X := K.binds r v j s X ∧
    (X = ⊥ ∨ ∀ t, j < t → t < s → ¬ Half c committee t (opposers (p.view r v t) X))

/-- The protocol with slow and fast locks that are given up, for a way to count and to propose. -/
def withGivingUp (c : Counting V B) (p : Proposing V B) (committee : Nat → Set V) (k n : Nat) :
    Protocol V B :=
  { withFast c p committee k n with
    kinds := [givingUp c committee p (slow k), givingUp c committee p (fast c committee n)] }

end Consensus.Slate.Voting

end
