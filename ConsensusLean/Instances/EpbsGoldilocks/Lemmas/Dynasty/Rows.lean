module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.FinalMonotone
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Nested
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # The rows of ePBS that do not depend on the quorum rule

Non-framing, nested outputs and monotone finality hold on every valid run of `epbsFamily ep`, for
every quorum rule in `ep`, so also with dynasties. -/

namespace Consensus.EpbsGoldilocks
open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **No honest validator is framed** (`RunTable.nonFraming`), for any quorum rule. -/
theorem epbs_nonFraming (rho : Model.Run (epbsFamily ep) E) (hv : rho.ExecutionValid) (v : V)
    (d : Time) (hd : rho.point.HonestAt v d) : ¬ rho.Slashable (evidenceBy rho d) v :=
  nonFraming_of_system (O := epbsSchema) Correct.nonFraming_unrestricted rho hv v d hd

/-- **Final is a prefix of stable, and stable of available** (`RunTable.nested`), for any quorum
rule. -/
theorem epbs_nested (rho : Model.Run (epbsFamily ep) E) (hv : rho.ExecutionValid)
    (c₁ c₂ : Capability) (g₁ g₂ : epbsSchema.Id) (hc : c₁.rank < c₂.rank)
    (h₁ : epbsSchema.output c₁ = some g₁) (h₂ : epbsSchema.output c₂ = some g₂) :
    (reads rho).Nested g₁ g₂ :=
  Correct.nested_unrestricted c₁ c₂ g₁ g₂ hc h₁ h₂ ⟨E, rho⟩ hv

/-- **An honest node's final output never rolls back** (`RunTable.finalMonotone`), for any quorum
rule. -/
theorem epbs_finalMonotone (rho : Model.Run (epbsFamily ep) E) (hv : rho.ExecutionValid)
    (g : epbsSchema.Id) (hg : epbsSchema.output .final = some g) : (reads rho).Monotone g 0 :=
  Correct.finalMonotone_unrestricted g hg ⟨E, rho⟩ hv

end Consensus.EpbsGoldilocks
end
