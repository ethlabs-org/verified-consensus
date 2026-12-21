module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

public section

namespace Consensus.Goldilocks.FG

/-- **A bound at the read does not reach old certificates.** Validator `0` holds all the weight of
an old table and leaves; validator `1` holds all the weight now. If `0` turns faulty after leaving,
the faulty never pass the current test, and yet they pass the old one. The library's
`FGChain/HonestRow` gives what does hold. -/
theorem later_faults_pass : ∃ (old now : Fin 2 → Nat) (F : Finset (Fin 2)),
    3 * ∑ v ∈ F, now v < 2 * ∑ v, now v ∧ 2 * ∑ v, old v ≤ 3 * ∑ v ∈ F, old v :=
  ⟨![1, 0], ![0, 1], {0}, by decide, by decide⟩

end Consensus.Goldilocks.FG
end
