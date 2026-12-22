module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations

public section

/-! # Guarantees of Goldilocks on every run: open proofs -/

namespace Consensus.Goldilocks
open Model AsChainShape

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **Nodes invent no transaction** (`AlwaysRun.noneInvented`), for any quorum rule. -/
theorem goldilocks_noneInvented (rho : Model.Run (goldilocksFamily S) E)
    (hs : rho.StructuralValid) :
    (∀ c g, schema.output c = some g → ∀ v i, i ≤ rho.events.length →
      rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
        (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
        ∃ o ∈ rho.ViewIdx v i, ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u) ∨
      rho.Forgery ∨ rho.HashCollision := by
  sorry

end Consensus.Goldilocks
end
