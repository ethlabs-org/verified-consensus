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
  obtain ⟨o1, o2⟩ := ho V B
  have hc := hn V
  exact ⟨(h.fromStart hc l1 o1 o2 hr).1, (h.again hc l1 l2 o1 o2 hr).1,
    (h.again hc l1 l2 o1 o2 hr).2, h.through le_rfl hc l1 l3
      (hB V B _ r k rfl hr (h.counting V B _ r hc hr)) o1 hr⟩

/-- **The paper level solves the generic problem**, with an available and a stable ledger. -/
theorem problem {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat}
    (hn : NumbersCount) (h : Claims V B k) :
    Solves (fun r : Run V B => r.Follows (goldilocks V B k))
      (fun r => r.outcome (goldilocks V B k)) k k :=
  solves (fun _ hr => Run.plain (hn V) hr) (fun r hr => (h r hr).2.1) (fun r hr => (h r hr).2.2.1)
    fun r hr => (h r hr).2.2.2

end Consensus.Layers.Steps.Paper
end
