module
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals

@[expose] public noncomputable section

/-! # Goldilocks on paper: the available chain

The chain with votes and locks of `Chain/Run`, where every validator counts once, the locks are slow
ones, and every slot has one proposer. -/

namespace Consensus.Layers.Modules.Paper

variable {V B : Type} [PartialOrder B] [OrderBot B] (k : Nat)

/-- The design. -/
def design : Design V B := .plain (slow k)

/-- When reads are covered: if all slots have been good, or `2 * k - 2` slots after an outage. -/
def calm : Calm V B := recovering (design k) (2 * k - 2)

/-- What it offers: safety and recovery, progress, and survival of outages of less than `k`
slots. -/
def terms : Terms (chainSystem (Led.chain (D := design (V := V) (B := B) k))) :=
  ((calmTerms _ (calm k)).and (dueTerms _ (Led.Due (calm k)))).and (outageTerms (design k) _ k k)

/-- **The claims.** -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat), 2 ≤ k →
  Meets (chainSystem (Led.chain (D := design (V := V) (B := B) k))) (terms k) ∧
    ∀ r : Led (design (V := V) (B := B) k), r.chain.VotesFollow (design k) (calm k) k k

end Consensus.Layers.Modules.Paper
end
