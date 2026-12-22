module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty

public section

/-! # Guarantees of ePBS on every run: open proofs -/

namespace Consensus.EpbsGoldilocks
open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **No honest read lists a transaction twice** (`AlwaysRun.noRepeats`), for any quorum rule. -/
theorem epbs_noRepeats (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid) :
    ∀ c g, epbsSchema.output c = some g → ∀ v i, i ≤ rho.events.length →
      rho.point.HonestAt v (rho.cutTime i) → (rho.readIdx g v i).Nodup := by
  sorry

/-- **Nodes invent no transaction** (`AlwaysRun.noneInvented`), for any quorum rule. -/
theorem epbs_noneInvented (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid) :
    (∀ c g, epbsSchema.output c = some g → ∀ v i, i ≤ rho.events.length →
      rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
        (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
        ∃ o ∈ rho.ViewIdx v i, ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u) ∨
      rho.Forgery ∨ rho.HashCollision := by
  sorry

/-- **No validator is framed before its signature is forged** (`AlwaysRun.nonFraming`), for any
quorum rule. -/
theorem epbs_nonFraming (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid) :
    ∀ v d, rho.point.HonestAt v d →
      ¬ rho.Slashable (evidenceBy rho d) v ∨ rho.Forged v d := by
  sorry

/-- **Two conflicting final reads convict a third of the validators**
(`AlwaysRun.finalAccountable`), with the stock quorum rule. -/
theorem epbs_finalAccountable [ep.Stock] (rho : Model.Run (epbsFamily ep) E)
    (hs : rho.StructuralValid) :
    ∀ g, epbsSchema.output .final = some g → Accountable (1 / 3) rho g ∨ rho.HashCollision := by
  sorry

/-- **The blocks that honest nodes hold are coherent**, on every run without a hash collision: their
roots differ, and slots rise along parents. -/
theorem epbs_held_coherent (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid)
    (hc : ¬ rho.HashCollision) :
    Goldilocks.Coherent {B : Beacon (Fintype.card V) | ∃ v i, i ≤ rho.events.length ∧
      rho.point.HonestAt v (rho.cutTime i) ∧ B ∈ (rho.stateBefore i v).st.node.fg.tree} := by
  sorry

end Consensus.EpbsGoldilocks
end
