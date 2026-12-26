module
public import ConsensusLeanTest.Layers.Modules.Restart.Run
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksCode
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals

@[expose] public noncomputable section

/-! # Goldilocks with nodes that sleep and restart: the available chain

As on paper, with slow locks and one proposer in every slot, but a node that restarts has lost all
but its locks. -/

namespace Consensus.Layers.Modules.Restarts

variable {V B : Type} [PartialOrder B] [OrderBot B] (k : Nat)

/-- The design. -/
def design : Design V B := (Slow.code k).restarting

/-- When reads are covered: if all slots have been good, or `2 * k - 2` slots after an outage. -/
def calm : Calm V B := recovering (design k) (2 * k - 2)

/-- What it offers, as on paper. -/
def terms : Terms (chainSystem (Led.chain (D := design (V := V) (B := B) k))) :=
  ((calmTerms _ (calm k)).and (dueTerms _ (Led.Due (calm k)))).and (outageTerms (design k) _ k k)

/-- **The claims**, on trees where a block has finitely many ancestors. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B],
  (∀ X : B, {Y | Y ≤ X}.Finite) → ∀ k : Nat, 2 ≤ k →
  Meets (chainSystem (Led.chain (D := design (V := V) (B := B) k))) (terms k) ∧
    ∀ r : Led (design (V := V) (B := B) k), r.chain.VotesFollow (design k) (calm k) k k

end Consensus.Layers.Modules.Restarts
end
