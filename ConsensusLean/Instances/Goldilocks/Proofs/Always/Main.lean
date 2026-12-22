module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.TraceDefs
import ConsensusLean.Instances.Goldilocks.Proofs.Always.Invented
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Rules
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GuardIdle
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Lemmas.Blocks.NoRepeats
import ConsensusLean.Lemmas.Model.Alone
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Problem.Facts.Transfer
import ConsensusLean.Lemmas.Shape.Trace
import ConsensusLean.Lemmas.Problem.DerivedFacts

public section

/-! # Guarantees of Goldilocks on every run

`goldilocks_always` holds for every quorum rule, so also with dynasties, and for the form of
accountability that the rule gives. `goldilocks_finalAccountable` gives it for the stock rule. The
proofs run over the compiled chain shape, and `of_shape` carries them to `goldilocksFamily`. -/

namespace Consensus.Goldilocks
open Model AsChainShape Shape Simulation

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- What holds of the compiled shape holds of `goldilocksFamily`. -/
private theorem of_shape (S : Setup) {p : ProtocolFamily schema → Prop}
    (h : p (compiled (goldilocks S))) : p (goldilocksFamily S) := by
  rw [goldilocksFamily_eq S]; exact h

private theorem shape_nested (rho : Model.Run (compiled (goldilocks S)) E)
    (hs : rho.StructuralValid) (c₁ c₂ : Capability) (g₁ g₂ : schema.Id) (hc : c₁.rank < c₂.rank)
    (h₁ : schema.output c₁ = some g₁) (h₂ : schema.output c₂ = some g₂) :
    (reads rho).Nested g₁ g₂ := by
  have e : reads rho = (chainTrace rho).map Blocks.ledgerOf := ledgerTrace rho
  have h := (rules_nested S rho hs).map Blocks.ledgerOf_prefix
  rw [e]
  cases c₁ <;> cases c₂ <;> cases h₁ <;> cases h₂ <;>
    first | exact h | exact fun _ _ _ _ => List.prefix_rfl | exact absurd hc (by decide)

private theorem shape_finalMonotone (rho : Model.Run (compiled (goldilocks S)) E)
    (hs : rho.StructuralValid) (g : schema.Id) (hg : schema.output .final = some g) :
    (reads rho).Monotone g 0 := by
  have e : reads rho = (chainTrace rho).map Blocks.ledgerOf := ledgerTrace rho
  cases hg
  rw [e]
  simp only [Trace.Monotone, Trace.map_point]
  exact (rules_finalMonotone S rho hs).map Blocks.ledgerOf_prefix

private theorem shape_noRepeats (rho : Model.Run (compiled (goldilocks S)) E) (g : schema.Id)
    (v : V) (i : Nat) : (rho.readIdx g v i).Nodup := by
  have e : reads rho = (chainTrace rho).map Blocks.ledgerOf := ledgerTrace rho
  change ((reads rho).read g v i).Nodup
  rw [e, Trace.map_read]
  exact Blocks.ledgerOf_nodup _

private theorem shape_accountable [S.Stock] (rho : Model.Run (compiled (goldilocks S)) E)
    (hs : rho.StructuralValid) (g : schema.Id) (hg : schema.output .final = some g) :
    Accountable (1 / 3) rho g ∨ rho.HashCollision := by
  by_cases hc : rho.HashCollision
  · exact .inr hc
  refine .inl fun u v i j hi hj hu hv => ?_
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  cases hg
  refine (rules_finalAccountable S rho hn hs hc hi.1 hj.1 hu hv).imp
    (fun h => h.imp Blocks.ledgerOf_prefix Blocks.ledgerOf_prefix) fun h => ?_
  have h3 : Fintype.card V ≤ 3 * (convicted rho.Slashable
      (rho.ViewIdx u i ∪ rho.ViewIdx v j)).card := by
    have hq : (S.params (pubOf E) hn).toParams.q = (2 * Fintype.card V + 2) / 3 := rfl
    rw [hq] at h
    omega
  have h3' : (Fintype.card V : ℚ) ≤ 3 * ((convicted rho.Slashable
      (rho.ViewIdx u i ∪ rho.ViewIdx v j)).card : ℚ) := by exact_mod_cast h3
  rw [mul_one_div, div_le_iff₀ (by norm_num)]
  exact h3'.trans_eq (mul_comm _ _)

/-- **Two conflicting final reads convict a third of the validators**
(`AlwaysRun.finalAccountable`), with the stock quorum rule. -/
theorem goldilocks_finalAccountable (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (rho : Model.Run (goldilocksFamily S) E) (hs : rho.StructuralValid) :
    ∀ g, schema.output .final = some g → Accountable (1 / 3) rho g ∨ rho.HashCollision :=
  have : S.Stock := ⟨hq⟩
  of_shape S (p := fun F => ∀ rho : Model.Run F E, rho.StructuralValid →
    ∀ g, schema.output .final = some g → Accountable (1 / 3) rho g ∨ rho.HashCollision)
    shape_accountable rho hs

/-- **The guarantees of Goldilocks on every run**, for any quorum rule, from its accountability. -/
theorem goldilocks_always (rho : Model.Run (goldilocksFamily S) E) (hs : rho.StructuralValid)
    {accountable : schema.Id → Prop}
    (h : ∀ g, schema.output .final = some g → accountable g ∨ rho.HashCollision) :
    AlwaysRun rho (goldilocksTxs S (pubOf E)) accountable where
  nested := of_shape S (p := fun F => ∀ rho : Model.Run F E, rho.StructuralValid →
    ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → schema.output c₁ = some g₁ → schema.output c₂ = some g₂ →
      (reads rho).Nested g₁ g₂) shape_nested rho hs
  finalMonotone := of_shape S (p := fun F => ∀ rho : Model.Run F E, rho.StructuralValid →
    ∀ g, schema.output .final = some g → (reads rho).Monotone g 0) shape_finalMonotone rho hs
  noRepeats _ g _ v i _ _ := of_shape S
    (p := fun F => ∀ rho : Model.Run F E, ∀ g v i, (rho.readIdx g v i).Nodup)
    shape_noRepeats rho g v i
  noneInvented := goldilocks_noneInvented S rho hs
  finalAccountable := h
  nonFraming _ _ := nonFraming_of (of_shape S (p := fun F => ∀ rho : Model.Run F E,
      rho.ExecutionValid → ∀ v d, rho.point.HonestAt v d →
        ¬ rho.Slashable (evidenceBy rho d) v) fun rho hv => nonFraming_of_system
      (sysOf_nonFraming _ _ _ fun r hr => guardIdle S r.2 hr) rho hv) hs

end Consensus.Goldilocks
end
