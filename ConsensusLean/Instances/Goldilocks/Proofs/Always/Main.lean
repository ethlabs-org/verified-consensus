module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
import ConsensusLean.Instances.Goldilocks.Proofs.Always.Open

public section

/-! # Guarantees of Goldilocks on every run

`goldilocks_always` holds for every quorum rule, so also with dynasties, and for the form of
accountability that the rule gives. -/

namespace Consensus.Goldilocks
open Model AsChainShape

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **The guarantees of Goldilocks on every run**, for any quorum rule, from its accountability. -/
theorem goldilocks_always (rho : Model.Run (goldilocksFamily S) E) (hs : rho.StructuralValid)
    {accountable : schema.Id → Prop}
    (h : ∀ g, schema.output .final = some g → accountable g ∨ rho.HashCollision) :
    AlwaysRun rho accountable where
  nested := goldilocks_nested rho hs
  finalMonotone := goldilocks_finalMonotone rho hs
  noRepeats := goldilocks_noRepeats rho hs
  noneInvented := goldilocks_noneInvented rho hs
  finalAccountable := h
  nonFraming := goldilocks_nonFraming rho hs

end Consensus.Goldilocks
end
