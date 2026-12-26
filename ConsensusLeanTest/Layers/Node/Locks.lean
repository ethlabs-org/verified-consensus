module
public import ConsensusLeanTest.Layers.Chain.Held
public import ConsensusLeanTest.Layers.Node.Keeper

@[expose] public section

/-! # How a node keeps locks of any rule

The keeper of slow locks (`Node.SlowLocks`) is made for one rule. This one takes any rule that needs
only recent results, and any way to move locks. A new rule needs no new keeper. -/

namespace Consensus.Layers.Node

open Chain

variable {V B : Type}

/-- What the keeper holds. -/
structure LockState (B : Type) where
  /-- What the node found in the last slots. All else is `none`. -/
  results : Nat → Option B
  /-- Its locks, each with the slot after which it was written. -/
  locks : Set (Nat × Lock B)

/-- What the node still knows of the slots up to `j`, when it has just written `n` about slot `j`:
of the slots before, only results. -/
def LockState.past (st : LockState B) (j : Nat) (n : Note V B) : Past V B j :=
  fun i _ => if i = j then n else ⟨∅, ∅, st.results i⟩

/-- The locks written before slot `s` that bind the vote of slot `s + 1`. -/
def LockState.before (st : LockState B) (s : Nat) : Set (Lock B) :=
  {L | ∃ i < s, (i, L) ∈ st.locks ∧ s < L.last}

/-- **The keeper of locks that are written by `writes` and moved by `moves`.** At the end of slot
`j` it moves its locks with the votes that the node used, and drops those that have expired. Then it
writes new ones by the rule, from what it still knows. It drops results that are `k` slots old. A
restart loses the results and keeps the locks. -/
def lockKeeper (k : Nat) (writes : LockRule V B) (moves : Nat → Votes V B → Lock B → Lock B) :
    Keeper V B where
  State := LockState B
  init := ⟨fun _ => none, ∅⟩
  step st j used n :=
    { results := fun i => if i = j then n.result else if j < i + k then st.results i else none
      locks := {x | (∃ L, (x.1, L) ∈ st.locks ∧ j < L.last ∧ x.2 = moves j used L) ∨
        x.1 = j ∧ x.2 ∈ writes j (st.past j n) (moves j used '' st.before j)} }
  binds st s votes := Lock.block '' (moves s votes '' st.before s)
  restart st := { st with results := fun _ => none }
  restart_init := rfl
  restart_twice _ := rfl

end Consensus.Layers.Node
end
