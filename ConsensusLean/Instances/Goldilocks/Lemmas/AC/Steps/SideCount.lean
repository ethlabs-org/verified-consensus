module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Views
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

public section

/-! # Goldilocks AC: the validator of a backed vote is a voter

A vote `x` is backed in a vote set `P` when `P` holds `x` or two distinct votes of its validator. -/

namespace Consensus.Goldilocks.AC

variable {n : Nat}

/-- **A backed vote's validator is a voter.** -/
theorem voter_of_backed {P : Set (Vote n)} {x : Vote n}
    (h : x ∈ P ∨ x.val ∈ equivocators P) : x.val ∈ voters P := by
  rcases h with h | ⟨a, ha, -, -, -, hav, -⟩
  · exact ⟨x, h, rfl⟩
  · exact ⟨a, ha, hav⟩

end Consensus.Goldilocks.AC

end
