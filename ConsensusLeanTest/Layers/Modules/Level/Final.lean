module
public import ConsensusLeanTest.Layers.Modules.Level.Paper
public import ConsensusLeanTest.Layers.Modules.Feature.Finality

@[expose] public section

/-! # Goldilocks on paper, with finality -/

namespace Consensus.Layers.Modules.Final

variable (V B : Type) [PartialOrder B] [OrderBot B] (k : Nat)

/-- A run of the available chain with a run of finality on it. -/
structure Run where
  led : Led (Paper.design (V := V) (B := B) k)
  finality : Finality V B
  rules : finality.Rules

/-- **The claims**: those of the available chain, with a final output; and finality never leaves the
confirmed chain. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat), 2 ≤ k →
  Meets (finalSystem (fun r : Run V B k => r.led.chain) (·.finality))
      (finalTerms (fun r : Run V B k => r.led.chain) (·.finality)
        (((calmTerms _ (Paper.calm k)).and (dueTerms _ fun r => r.led.Due (Paper.calm k))).and
          (outageTerms (Paper.design k) _ k k))) ∧
    ∀ r : Run V B k, r.finality.Agrees (Paper.design k) k k r.led.chain

end Consensus.Layers.Modules.Final
end
