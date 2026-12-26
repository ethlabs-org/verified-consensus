module
public import ConsensusLeanTest.Layers.Modules.Restart.Memory

@[expose] public section

/-! # Nodes that sleep and restart

The chain of `Chain/Run`, where a node has only the locks that it remembers. A node that did not
take part in a slot restarts before the next one in which it does: it loses all votes and results,
and keeps its locks. It takes part in a slot (`Run.awake`) if it is awake from the start of the
slot until the slot is confirmed, so the first time after a restart is the first full slot, and it
can vote in the slot after that. The votes that it lost are those of slots in which it did not take
part, and no rule reads them. There are no messages and no clocks here. -/

namespace Consensus.Layers.Modules.Node

variable {V B : Type} [PartialOrder B] (c : Code V B)

open Classical in
/-- What node `v` remembers after each slot, given who takes part in which slot, and the results. -/
noncomputable def memory (awake : Nat → Set V) (result : V → Nat → Option B) (v : V) :
    Nat → Memory B
  | 0 => if v ∈ awake 0 then (⟨[], []⟩ : Memory B).record c 0 (result v 0) else ⟨[], []⟩
  | s + 1 =>
    let m := memory awake result v s
    if v ∈ awake (s + 1) then
      (if v ∈ awake s then m else m.restart).record c (s + 1) (result v (s + 1))
    else m

/-- **The locks that a node remembers**, as a lock rule: in slot `s`, those stored after the slot
before. A lock holds the node on its block and on all blocks below. -/
def remembered : LockRule V B := fun r v j s =>
  {X | (∃ Y, (j, Y) ∈ (memory c r.awake r.result v (s - 1)).locks ∧ X ≤ Y) ∧ s ≤ j + c.life}

/-- The design of a chain whose nodes restart. -/
def Code.restarting [OrderBot B] : Design V B := .simple c.size (remembered c)

end Consensus.Layers.Modules.Node
end
