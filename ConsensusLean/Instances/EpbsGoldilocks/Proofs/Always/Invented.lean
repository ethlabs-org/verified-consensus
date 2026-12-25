module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReadSource
import ConsensusLean.Lemmas.Model.Invented
import ConsensusLean.Lemmas.Model.Protection

public section

/-! # ePBS nodes invent no transaction

A transaction that an honest node reads is listed by a signed object in its view (`read_source`). If
the signer is still honest and no signature was forged, the signer released the object, and the
transaction was in its mempool. -/

namespace Consensus.EpbsGoldilocks
open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **Nodes invent no transaction** (`AlwaysRun.noneInvented`), for any quorum rule. -/
theorem epbs_noneInvented (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid) :
    (∀ c g, epbsSchema.output c = some g → ∀ v i, i ≤ rho.events.length →
      rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
        (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
        ∃ o ∈ rho.ViewIdx v i, x ∈ epbsTxs ep (pubOf E) o ∧
          ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u) ∨
      rho.Forgery ∨ rho.HashCollision := by
  by_cases hf : rho.Forgery
  · exact .inr (.inl hf)
  refine .inl fun _ g _ v i hi _ x hx => ?_
  obtain ⟨-, -, -, -, -, d, hd, -, hin, u, hsg, hsent⟩ := read_source rho hx
  by_cases hu : u ∈ rho.faultyAt (rho.cutTime i)
  · exact .inr ⟨d, hd, hin, u, hu, hsg⟩
  · obtain ⟨j, hj, t, hse, hr⟩ := rho.signed_seen_released ⟨hs, hf⟩ hi hd hu hsg
    exact .inl (rho.inbox_of_mempool hs hi hj hse (hsent j t hse hr))

end Consensus.EpbsGoldilocks
end
