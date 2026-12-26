module
public import ConsensusLeanTest.Layers.Modules.Chain.Run

@[expose] public section

/-! # What a node remembers from slot to slot

A node keeps recent results, and a list of locks. After each slot it adds the result of the slot and
a new lock, and drops what is too old. When it restarts it loses the results, but not the locks. -/

namespace Consensus.Layers.Modules.Node

variable {V B : Type} [PartialOrder B]

open Classical in
/-- The highest block with a property, if there is one. -/
noncomputable def highest (p : B → Prop) : Option B :=
  if h : ∃ X, p X ∧ ∀ Y, p Y → Y ≤ X then some h.choose else none

/-- What differs between the programs of the family. -/
structure Code (V B : Type) where
  /-- How much a set of validators counts in a slot. -/
  size : Nat → Set V → Nat
  /-- How many results are kept, and the block to lock on after a slot, given these results. -/
  keep : Nat
  lock : (Nat → Option B) → Nat → Option B
  /-- For how many slots a lock binds. -/
  life : Nat

/-- Recent results and locks, each a block with its slot. -/
structure Memory (B : Type) where
  results : List (Nat × B)
  locks : List (Nat × B)

namespace Memory

variable (m : Memory B)

/-- The result of slot `i`, if it is remembered. -/
def result (i : Nat) : Option B := (m.results.find? (·.1 = i)).map Prod.snd

/-- `X` is a stored lock that binds the vote of slot `s`. -/
def Bound (c : Code V B) (s : Nat) (X : B) : Prop :=
  ∃ x ∈ m.locks, x.2 = X ∧ x.1 + 2 ≤ s ∧ s ≤ x.1 + c.life

/-- **The end of slot `j`** with this result: store it, write a lock, and drop old results and
locks. -/
def record (c : Code V B) (j : Nat) (result : Option B) : Memory B :=
  let m := { m with
    results := (result.map (j, ·)).toList ++ m.results.filter fun x : Nat × B => j < x.1 + c.keep }
  { m with
    locks := ((c.lock m.result j).map (j, ·)).toList ++
      m.locks.filter fun x : Nat × B => j + 1 ≤ x.1 + c.life }

/-- **A restart** loses the results. -/
def restart : Memory B := { m with results := [] }

end Memory

end Consensus.Layers.Modules.Node
end
