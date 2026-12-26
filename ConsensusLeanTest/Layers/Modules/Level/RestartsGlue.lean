module
public import ConsensusLeanTest.Layers.Modules.Level.Restarts
public import ConsensusLeanTest.Layers.Modules.Level.Paper
public import ConsensusLeanTest.Layers.Modules.Restart.Glue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksCodeObligations

public section

/-! # The claims with restarts follow from those of the paper level -/

namespace Consensus.Layers.Modules.Restarts

variable {V B : Type} [PartialOrder B] [OrderBot B] {k : Nat}

theorem same (coded : Slow.Coded) (remembers : Node.Remembers) (hk : 2 ≤ k)
    (fin : ∀ X : B, {Y | Y ≤ X}.Finite) :
    Node.Same (Slow.code k : Node.Code V B) (Paper.design k) :=
  Node.same remembers (Nat.le_of_succ_le hk) rfl (fun tree => coded V B k (by omega) tree fin)
    (Slow.backed (by omega)) Slow.rooted

/-- **The level refines the paper level.** -/
noncomputable def refines (coded : Slow.Coded) (remembers : Node.Remembers) (hk : 2 ≤ k)
    (fin : ∀ X : B, {Y | Y ≤ X}.Finite) :
    Refines (chainSystem (Led.chain (D := design (V := V) (B := B) k))) (terms k)
      (chainSystem (Led.chain (D := Paper.design (V := V) (B := B) k))) (Paper.terms k) :=
  (same coded remembers hk fin).refines (2 * k - 2) k k

theorem claims (paper : Paper.Claims) (coded : Slow.Coded) (remembers : Node.Remembers) :
    Claims := by
  intro V B _ _ _ fin k hk
  have h := same (V := V) coded remembers hk fin
  exact ⟨(refines coded remembers hk fin).meets (fun r => r.follows.tree) (paper V B k hk).1,
    fun r => h.votesFollow r ((paper V B k hk).2 (h.led r))⟩

end Consensus.Layers.Modules.Restarts
end
