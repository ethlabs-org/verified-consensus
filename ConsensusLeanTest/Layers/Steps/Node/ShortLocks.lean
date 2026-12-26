module
public import ConsensusLeanTest.Layers.Steps.Node.SlowLocks

@[expose] public section

/-! # How a node keeps slow locks with a lifetime of their own -/

namespace Consensus.Layers.Steps.Node

open Chain

variable {V B : Type} [SemilatticeInf B] [OrderBot B]

/-- **The keeper of locks that bind for `l` slots.** As `slowKeeper`: results are kept for `k`
slots, but a lock of slot `i` binds votes in slots `i + 2` to `i + l`, and is then dropped. -/
def shortKeeper (k l : Nat) : Keeper V B where
  State := SlowState B
  init := ⟨[], []⟩
  step st j n :=
    let results := (n.result.toList.map fun R => (j, R)) ++ st.results.filter fun x => j < x.1 + k
    let locks := st.locks.filter fun x => j < x.1 + l
    ⟨results, if results.length = k then (j, common (results.map (·.2))) :: locks else locks⟩
  binds st s := {X | ∃ x ∈ st.locks, x.1 + 2 ≤ s ∧ s ≤ x.1 + l ∧ X ≤ x.2}
  restart st := { st with results := [] }
  restart_init := rfl
  restart_twice _ := rfl

end Consensus.Layers.Steps.Node
end
