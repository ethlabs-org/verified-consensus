module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions

public section

/-! # Goldilocks AC: backing for declared votes

A vote is backed in a set when the set holds that vote or two distinct votes of its validator.
This is the relation `ShouldCountDeclaredVote` reads on the pool. -/

namespace Consensus.Goldilocks.AC

variable {n : Nat}

/-- **Backing grows with the vote set.** -/
theorem backed_mono {P Q : Set (Vote n)} (hPQ : P ⊆ Q) {x : Vote n}
    (h : x ∈ P ∨ x.val ∈ equivocators P) : x ∈ Q ∨ x.val ∈ equivocators Q := by
  rcases h with h | ⟨a, ha, b, hb, hab, hav, hbv⟩
  · exact Or.inl (hPQ h)
  · exact Or.inr ⟨a, hPQ ha, b, hPQ hb, hab, hav, hbv⟩

end Consensus.Goldilocks.AC

end
