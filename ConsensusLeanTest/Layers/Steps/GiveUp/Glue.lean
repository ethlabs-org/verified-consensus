module
public import ConsensusLeanTest.Layers.Steps.Chain.Glue
public import ConsensusLeanTest.Layers.Steps.GiveUp.Level
public import ConsensusLeanTest.Layers.Steps.GiveUp.Obligations
public import ConsensusLeanTest.Layers.Steps.Paper.Obligations

public section

/-! # The obligations give the claims with locks that can be given up -/

namespace Consensus.Layers.Steps.GiveUp

open Chain Paper

theorem claims (h : ChainWorks) (hn : NumbersCount) (ho : OneProposal) (hl : HeldLocking)
    (hB : HeldBacked) (ha : HeldArmed) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {k c : Nat} (hc : c ≤ k) : Claims V B k c := by
  intro committee r P hr
  have l := hl V B P.size committee k c hr.tree hc
  obtain ⟨h1, h2, h3⟩ := h.fromStart (P := P) (hn V) l (ho V B).1 (ho V B).2 hr
  exact ⟨h1, h2, h3, fun hf => h.throughArmed le_rfl (hn V) l
    (ha V B P r committee k c rfl (hn V) hr hf)
    (hB V B P r committee k c (hn V) hr (h.counting V B P r (hn V) hr) hc hf) (ho V B).1 hr⟩

end Consensus.Layers.Steps.GiveUp
end
