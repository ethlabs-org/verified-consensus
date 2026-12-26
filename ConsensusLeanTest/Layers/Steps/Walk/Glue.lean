module
public import ConsensusLeanTest.Layers.Steps.Chain.Glue
public import ConsensusLeanTest.Layers.Steps.Paper.Obligations
public import ConsensusLeanTest.Layers.Steps.Walk.Level
public import ConsensusLeanTest.Layers.Steps.Walk.Obligations

public section

/-! # The obligations give the claims with the walk -/

namespace Consensus.Layers.Steps.Walk

open Chain Paper

theorem claims (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks) (hB : SlowLocksBacked)
    (ho : OneProposal) (hW : WalkChooses) (hE : WalkEnds) {V B : Type} [Finite V] [PartialOrder B]
    [OrderBot B] {k : Nat} : Claims V B k := by
  intro known rank r P hi hk hr
  obtain ⟨l1, l2, l3⟩ := hl V B k hr.tree
  obtain ⟨b1, b2⟩ := ho V B
  have c := h.counting V B P r (hn V) hr
  obtain ⟨u, e, a⟩ := hW V B _ known rank _ _ r (hn V) hk c hr
  have l := l1.resting (P := P) (r := r) fun _ => rfl
  have s := h.recovery V B P r k c u e l (fun _ => l2) b1 hr
  exact ⟨hE V B _ known rank _ _ r k hk.finite l1, fun g => (s g).1,
    fun g s' p Q h3 h4 => (s g).2 s' p Q h3 h4 (b2 _) (a s' (h3.1 s' h3.2.1)),
    h.outage V B P r k k c u l (l3.armed fun _ => rfl) (hB V B P r k hr c u) b1 hr⟩

end Consensus.Layers.Steps.Walk
end
