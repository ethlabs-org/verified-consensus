module
public import ConsensusLeanTest.Layers.Steps.Node.Keeper
public import Mathlib.Order.Lattice

@[expose] public section

/-! # How a node keeps slow locks -/

namespace Consensus.Layers.Steps.Node

open Chain

variable {V B : Type} [SemilatticeInf B] [OrderBot B]

/-- The last common block of the chains that end in the blocks of a list. -/
def common : List B → B
  | [] => ⊥
  | [R] => R
  | R :: L => R ⊓ common L

/-- What the slow-lock keeper holds: results of the last `k` slots, and locks. Each comes with its
slot. -/
structure SlowState (B : Type) where
  results : List (Nat × B)
  locks : List (Nat × B)

/-- **The keeper of slow locks.** At the end of slot `j` it drops results that are `k` slots old,
and locks that bind no vote after slot `j`. If it now holds results of `k` slots in a row, it writes
a lock on their last common block. A restart
loses the results and keeps the locks. A lock of slot `i` binds votes in slots `i + 2` to `i + k`.
-/
def slowKeeper (k : Nat) : Keeper V B where
  State := SlowState B
  init := ⟨[], []⟩
  step st j n :=
    let results := (n.result.toList.map fun R => (j, R)) ++ st.results.filter fun x => j < x.1 + k
    let locks := st.locks.filter fun x => j < x.1 + k
    ⟨results, if results.length = k then (j, common (results.map (·.2))) :: locks else locks⟩
  binds st s := {X | ∃ x ∈ st.locks, x.1 + 2 ≤ s ∧ s ≤ x.1 + k ∧ X ≤ x.2}
  restart st := { st with results := [] }
  restart_init := rfl
  restart_twice _ := rfl

end Consensus.Layers.Steps.Node
end
