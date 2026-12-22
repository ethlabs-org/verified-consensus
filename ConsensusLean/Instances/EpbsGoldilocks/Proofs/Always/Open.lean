module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

public section

/-! # Guarantees of ePBS on every run: open proofs -/

namespace Consensus.EpbsGoldilocks
open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **Nodes invent no transaction** (`AlwaysRun.noneInvented`), for any quorum rule. -/
theorem epbs_noneInvented (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid) :
    (∀ c g, epbsSchema.output c = some g → ∀ v i, i ≤ rho.events.length →
      rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
        (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
        ∃ o ∈ rho.ViewIdx v i, ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u) ∨
      rho.Forgery ∨ rho.HashCollision := by
  sorry

end Consensus.EpbsGoldilocks
end
