module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.Chain.Held

@[expose] public section

/-! # Still to be proved for locks that move

Once for all rules, and for all reasons to move a lock back. -/

namespace Consensus.Layers.Steps.Chain

/-- **What a rule must do** to be put together with others: its locks bind for `k` slots at most.
Each rests on the result of its last slot. It fits all locks that the node holds then, or rests on
the results of `k` slots in a row. -/
structure Writer.Sound {V B : Type} [PartialOrder B] (w : Writer V B) (k : Nat) : Prop where
  life : w.life ≤ k
  rests : 2 ≤ w.life → ∀ n j held, ∀ X ∈ w.writes n j held, ∃ R, (n j).result = some R ∧ X ≤ R
  fits : ∀ n j held, ∀ X ∈ w.writes n j held, (∀ Y ∈ held, OneChain X Y) ∨
    ∀ i, j < i + k → i ≤ j → ∃ R, (n i).result = some R ∧ X ≤ R

/-- **Rules that are sound can be put together, and their locks may move back for any reason.** They
still are on one chain, and rest on a result. -/
def MovingLocking : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (rules : Set (Writer V B))
  (stays : (Nat → Note V B) → Nat → B → Prop) (k : Nat), Tree B → (∀ w ∈ rules, w.Sound k) →
    Locking (movingLocks rules stays) k

end Consensus.Layers.Steps.Chain
end
