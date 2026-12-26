module
public import ConsensusLeanTest.Layers.Steps.Chain.Glue
public import ConsensusLeanTest.Layers.Steps.Paper.Obligations

public section

/-! # The obligations give the claims of the paper level -/

namespace Consensus.Layers.Steps.Paper

open Chain

theorem claims (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks) (hB : SlowLocksBacked)
    (ho : OneProposal) (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat) :
    Claims V B k := by
  intro r hr
  obtain ⟨l1, l2, l3⟩ := hl V B k hr.tree
  exact h.all le_rfl (hn V) l1 l2 l3 (hB V B _ r k hr) (ho V B).1 (ho V B).2 hr

/-- **The paper level solves the generic problem**, with an available and a stable ledger. -/
theorem problem {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat}
    (hn : NumbersCount) (h : Claims V B k) :
    Solves (fun r : Run V B => r.Follows (goldilocks V B k))
      (fun r => r.outcome (goldilocks V B k)) k k :=
  solves (fun _ hr => Run.plain (hn V) hr) (fun r hr => (h r hr).2.1) (fun r hr => (h r hr).2.2.1)
    fun r hr => (h r hr).2.2.2

end Consensus.Layers.Steps.Paper
end
