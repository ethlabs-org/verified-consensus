module
public import ConsensusLeanTest.Layers.Chain.OutputGlue
public import ConsensusLeanTest.Layers.Combined.TodayOutput

public section

/-! # The claims about today's output follow from those about the chain -/

namespace Consensus.Layers.Today

open Chain

theorem output_claims {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}
    (hc : Counts fun (_ : Nat) (A : Set V) => A.ncard) (hf : OutputFacts V B k c)
    (h : Claims V B k c) : OutputClaims V B k c := by
  intro committee rank r f justified K honest head Φ P d hr hh
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf committee rank r f justified K honest head hr hh
  have G := h committee rank r f justified K honest hr
  have R := Run.display_rules hc hr.chain f1 f2 (fun _ _ _ h => (Option.some.inj h).ge) f3
  exact ⟨R.safe_start f4 G.safe, R.hasAll f4 G.safe,
    fun few => R.live f4 G.safe ((G.all few).1.live 0 (Or.inl rfl)),
    fun few => R.survives (f5 few) G.safe (G.survives few)⟩

end Consensus.Layers.Today
end
