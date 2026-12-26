module
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Feature.Payloads

@[expose] public noncomputable section

/-! # ePBS on paper: the available chain

The chain of `Chain/Run` with slow locks, and blocks whose payload may be missing. -/

namespace Consensus.Layers.Modules.Epbs

variable {V B : Type} [PartialOrder B] [OrderBot B] (k : Nat)

/-- The design: every validator counts once, and locks are slow. -/
def design : Design V B := .plain (slow k)

/-- When reads are covered: if all slots have been good, or `2 * k - 2` slots after an outage. -/
def calm : Calm V B := recovering (design k) (2 * k - 2)

/-- What it offers. -/
def terms : Terms (chainSystem (Paid.chain (D := design (V := V) (B := B) k))) :=
  ((calmTerms _ (calm k)).and (dueTerms _ (Paid.Due (calm k)))).and (outageTerms (design k) _ k k)

/-- **The claims.** -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat), 2 ≤ k →
  Meets (chainSystem (Paid.chain (D := design (V := V) (B := B) k))) (terms k) ∧
    ∀ r : Paid (design (V := V) (B := B) k), r.PayloadsSeen

end Consensus.Layers.Modules.Epbs
end
