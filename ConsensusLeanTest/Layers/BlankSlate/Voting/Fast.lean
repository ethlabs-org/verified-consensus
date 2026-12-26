module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Slow
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Heard

@[expose] public section

/-! # Locks: the fast lock -/

namespace Consensus.Slate.Voting

open Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B]

/-- At least half of the committee of the slot is in `S`, as `c` counts: the members outside `S`
do not outnumber those inside. -/
def Half (c : Counting V B) (committee : Nat → Set V) (j : Nat) (S : Set V) : Prop :=
  ¬ c.Outnumber j (committee j \ S) (committee j ∩ S)

/-- **The fast lock.** A committee is given for each slot. After slot `j`, a node writes a fast lock
on the highest block below its result that at least half of the committee supports, unless the block
conflicts with a lock, of any kind, that the node holds in slot `j + 1`. The lock binds votes in the
slots `j + 2` to `j + n`. -/
def fast (c : Counting V B) (committee : Nat → Set V) (n : Nat) : LockKind V B where
  writes r v j X := ∃ R, r.result v j = some R ∧ X ≤ R ∧
    Half c committee j (support (r.seen v j 2) (r.seen v j 6) X) ∧
    (∀ Y, Y ≤ R → Half c committee j (support (r.seen v j 2) (r.seen v j 6) Y) → Y ≤ X) ∧
    ∀ Y, r.locked v (j + 1) Y → OneChain X Y
  life := n

/-- The protocol with slow and fast locks, for a way to count and a way to propose. To survive an
outage it assumes of every slot that all who may vote are in the committee, and that the others are
fewer than half of it. -/
def withFast (c : Counting V B) (p : Proposing V B) (committee : Nat → Set V) (k n : Nat) :
    Protocol V B where
  counting := c
  kinds := [slow k, fast c committee n]
  proposing := p
  span := k
  life := k
  hold := k
  calm r := ∀ s, r.voters s ∪ r.others s ⊆ committee s ∧
    c.Outnumber s (committee s \ r.others s) (r.others s)

end Consensus.Slate.Voting

end
