module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Headline
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GuardIdle
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Problem.Facts.Transfer
import ConsensusLean.Lemmas.Shape.Trace

public section

/-! # The rows of Goldilocks that do not depend on the quorum rule

Non-framing, nested outputs and monotone finality hold on every valid run of `goldilocksFamily S`,
for every quorum rule in `S`, so also with dynasties. -/

namespace Consensus.Goldilocks.DynastyRule
open Model AsChainShape Shape Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- What holds of the compiled shape holds of `goldilocksFamily`. -/
private theorem of_shape (S : Setup) {p : ProtocolFamily schema → Prop}
    (h : p (compiled (goldilocks S))) : p (goldilocksFamily S) := by
  rw [goldilocksFamily_eq S]; exact h

/-- **No honest validator is framed** (`RunTable.nonFraming`), for any quorum rule. -/
theorem goldilocks_nonFraming (S : Setup) (rho : Model.Run (goldilocksFamily S) E)
    (hv : rho.ExecutionValid) (v : V) (d : Time) (hd : rho.point.HonestAt v d) :
    ¬ rho.Slashable (evidenceBy rho d) v :=
  of_shape S (p := fun F => ∀ rho : Model.Run F E, rho.ExecutionValid → ∀ v d,
      rho.point.HonestAt v d → ¬ rho.Slashable (evidenceBy rho d) v)
    (fun rho hv => nonFraming_of_system
      (sysOf_nonFraming _ _ _ fun r hr => guardIdle S r.2 hr) rho hv) rho hv v d hd

/-- **Final is a prefix of stable, and stable of available** (`RunTable.nested`), for any quorum
rule. -/
theorem goldilocks_nested (S : Setup) (rho : Model.Run (goldilocksFamily S) E)
    (hv : rho.ExecutionValid) (c₁ c₂ : Capability) (g₁ g₂ : schema.Id) (hc : c₁.rank < c₂.rank)
    (h₁ : schema.output c₁ = some g₁) (h₂ : schema.output c₂ = some g₂) :
    (reads rho).Nested g₁ g₂ := by
  refine of_shape S (p := fun F => ∀ rho : Model.Run F E, rho.ExecutionValid →
    (reads rho).Nested g₁ g₂) (fun rho hv => ?_) rho hv
  have e : reads rho = (chainTrace rho).map Blocks.ledgerOf := ledgerTrace rho
  have h := (engine_nested_at S rho hv).map Blocks.ledgerOf_prefix
  rw [e]
  cases c₁ <;> cases c₂ <;> cases h₁ <;> cases h₂ <;>
    first | exact h | exact fun _ _ _ _ => List.prefix_rfl | exact absurd hc (by decide)

/-- **An honest node's final output never rolls back** (`RunTable.finalMonotone`), for any quorum
rule. -/
theorem goldilocks_finalMonotone (S : Setup) (rho : Model.Run (goldilocksFamily S) E)
    (hv : rho.ExecutionValid) (g : schema.Id) (hg : schema.output .final = some g) :
    (reads rho).Monotone g 0 := by
  refine of_shape S (p := fun F => ∀ rho : Model.Run F E, rho.ExecutionValid →
    (reads rho).Monotone g 0) (fun rho hv => ?_) rho hv
  have e : reads rho = (chainTrace rho).map Blocks.ledgerOf := ledgerTrace rho
  cases hg
  rw [e]
  simp only [Trace.Monotone, Trace.map_point]
  exact (engine_finalMonotone_at S rho hv).map Blocks.ledgerOf_prefix

end Consensus.Goldilocks.DynastyRule
end
