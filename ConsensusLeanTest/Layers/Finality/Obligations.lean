module
public import ConsensusLeanTest.Layers.Chain.Laws
public import ConsensusLeanTest.Layers.Finality.Level

@[expose] public section

/-! # Still to be proved for finality

The only fact about the available chain that finality needs is `Chain.LocksStay`. -/

namespace Consensus.Layers.Finality

open Chain

/-- **A conflict shows two sets of voters whose common members offend**, whatever is enough. The two
sets were enough for blocks with which one height was left. -/
def ConflictShows : Prop := ∀ (V B : Type) [PartialOrder B] (f : Record V B)
  (enough : B → Set V → Prop), f.Rules enough → f.Conflict →
    ∃ b b' h T T' S S', Record.Passed enough (f.leaving b) (h, T) ∧
      Record.Passed enough (f.leaving b') (h, T') ∧ enough T S ∧ enough T' S' ∧
        S ∩ S' ⊆ {v | f.Offends v}

/-- Two sets of two thirds have a third in common. -/
def TwoThirdsMeet : Prop := ∀ (V : Type) [Finite V] (S S' : Set V), 2 * Nat.card V ≤ 3 * S.ncard →
  2 * Nat.card V ≤ 3 * S'.ncard → Nat.card V ≤ 3 * (S ∩ S').ncard

end Consensus.Layers.Finality
end
