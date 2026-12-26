module
public import ConsensusLeanTest.Layers.BlankSlate.Finality.Rules

@[expose] public section

/-! # Quorums: two thirds of a fixed set -/

namespace Consensus.Slate.Finality

variable {V B : Type}

/-- **A fixed set of validators.** Two thirds of all validators are enough, on every chain. -/
def fixed : Quorums V B where
  enough _ S := 2 * Nat.card V ≤ 3 * S.ncard
  third _ _ S := Nat.card V ≤ 3 * S.ncard

end Consensus.Slate.Finality

end
