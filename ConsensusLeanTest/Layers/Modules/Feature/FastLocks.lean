module
public import ConsensusLeanTest.Layers.Modules.Chain.Run

@[expose] public section

/-! # Fast locks

After one slot, a node locks on the highest block below its result that at least half of the
committee supports, unless this conflicts with a lock that it still holds. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B]

/-- `X` is below the result of `v` in slot `j`, and at least half of the committee supports it. -/
def HalfSupports (size : Nat → Set V → Nat) (committee : Nat → Set V) (r : Run V B) (v : V)
    (j : Nat) (X : B) : Prop :=
  (∃ R, r.result v j = some R ∧ X ≤ R) ∧
    size j (committee j) ≤ 2 * size j (support (r.seen v j 2) (r.seen v j 6) X)

/-- **Fast locks.** The lock after slot `j` binds votes in slots `j + 2` to `j + c`. A lock is still
held if it binds a vote in slot `j + 1` or later. -/
def fast (size : Nat → Set V → Nat) (committee : Nat → Set V) (c : Nat) : LockRule V B :=
  fun r v j => {L | L.last = j + c ∧ HalfSupports size committee r v j L.block ∧
    (∀ Y, HalfSupports size committee r v j Y → Y ≤ L.block) ∧
    ∀ i < j, ∀ M ∈ r.locks v i, j + 1 ≤ M.last → OneChain L.block M.block}

/-- In every slot the others are fewer than half of the committee. -/
def FewOthers (size : Nat → Set V → Nat) (committee : Nat → Set V) (r : Run V B) : Prop :=
  ∀ s, 2 * size s (r.others s) < size s (committee s)

end Consensus.Layers.Modules
end
