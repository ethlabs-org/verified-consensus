module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State

public section

/-! # Guarantees of Goldilocks on every run: open proofs -/

namespace Consensus.Goldilocks
open Model AsChainShape

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **Final is a prefix of stable, and stable of available** (`AlwaysRun.nested`), for any quorum
rule. -/
theorem goldilocks_nested (rho : Model.Run (goldilocksFamily S) E) (hs : rho.StructuralValid) :
    ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → schema.output c₁ = some g₁ → schema.output c₂ = some g₂ →
      (reads rho).Nested g₁ g₂ := by
  sorry

/-- **An honest node's final output never rolls back** (`AlwaysRun.finalMonotone`), for any quorum
rule. -/
theorem goldilocks_finalMonotone (rho : Model.Run (goldilocksFamily S) E)
    (hs : rho.StructuralValid) :
    ∀ g, schema.output .final = some g → (reads rho).Monotone g 0 := by
  sorry

/-- **No honest read lists a transaction twice** (`AlwaysRun.noRepeats`), for any quorum rule. -/
theorem goldilocks_noRepeats (rho : Model.Run (goldilocksFamily S) E) (hs : rho.StructuralValid) :
    ∀ c g, schema.output c = some g → ∀ v i, i ≤ rho.events.length →
      rho.point.HonestAt v (rho.cutTime i) → (rho.readIdx g v i).Nodup := by
  sorry

/-- **Nodes invent no transaction** (`AlwaysRun.noneInvented`), for any quorum rule. -/
theorem goldilocks_noneInvented (rho : Model.Run (goldilocksFamily S) E)
    (hs : rho.StructuralValid) :
    (∀ c g, schema.output c = some g → ∀ v i, i ≤ rho.events.length →
      rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
        (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
        ∃ o ∈ rho.ViewIdx v i, ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u) ∨
      rho.Forgery ∨ rho.HashCollision := by
  sorry

/-- **No validator is framed before its signature is forged** (`AlwaysRun.nonFraming`), for any
quorum rule. -/
theorem goldilocks_nonFraming (rho : Model.Run (goldilocksFamily S) E)
    (hs : rho.StructuralValid) :
    ∀ v d, rho.point.HonestAt v d →
      ¬ rho.Slashable (evidenceBy rho d) v ∨ rho.Forged v d := by
  sorry

/-- **Two conflicting final reads convict a third of the validators**
(`AlwaysRun.finalAccountable`), with the stock quorum rule. -/
theorem goldilocks_finalAccountable (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (rho : Model.Run (goldilocksFamily S) E) (hs : rho.StructuralValid) :
    ∀ g, schema.output .final = some g → Accountable (1 / 3) rho g ∨ rho.HashCollision := by
  sorry

end Consensus.Goldilocks
end
