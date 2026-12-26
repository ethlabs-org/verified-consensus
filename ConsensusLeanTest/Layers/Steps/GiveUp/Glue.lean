module
public import ConsensusLeanTest.Layers.Steps.Chain.Glue
public import ConsensusLeanTest.Layers.Steps.GiveUp.Level
public import ConsensusLeanTest.Layers.Steps.GiveUp.Obligations
public import ConsensusLeanTest.Layers.Steps.Paper.Obligations

public section

/-! # The obligations give the claims with locks that can be given up -/

namespace Consensus.Layers.Steps.GiveUp

open Chain Paper

theorem claims (h : ChainWorks) (hn : NumbersCount) (ho : OneProposal) (hM : MovingLocking)
    (hS : BothSound)
    (hB : HeldBacked) (ha : HeldArmed) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {k c : Nat} (hc : c ≤ k) : Claims V B k c := by
  intro committee r P hr
  have ⟨s1, s2⟩ := hS V B P.size committee k c hc
  have l := hM V B {slowWriter k, fastWriter P.size committee c} (fun n i =>
    Tolerated P.size committee i (n i).used) k hr.tree (by rintro w (rfl | rfl); exacts [s1, s2])
  obtain ⟨h1, h2, h3⟩ := h.fromStart (hn V) l (ho V B).1 (ho V B).2 hr
  exact ⟨h1, h2, h3, fun hf => 
    have hC := h.counting V B P r (hn V) hr
    h.throughArmed (hn V) l (ha V B P r committee k c rfl (hn V) hr hf)
      (hB V B P r committee k c (hn V) hr hC (h.chooses V B _ _ _ r hC).1 hf) (ho V B).1 hr⟩

end Consensus.Layers.Steps.GiveUp
end
