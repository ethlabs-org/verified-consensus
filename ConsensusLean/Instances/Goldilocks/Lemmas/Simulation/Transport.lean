module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Chains
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Trace
public import ConsensusLean.Milestones.Shape.Claims
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Core
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.BlockView
import ConsensusLean.Lemmas.Model.Constant

public section

/-! # R.7/R.8 engine transport

Paper references are CLAIMS `goldilocks-claims.tex` R.7, R.8, F.2/F.3 and G1.5,
and SPEC `specs/goldilocks/tex/shared/composition.tex` §Blocks/§Model, pinned in
`docs/goldilocks-mapping.md` §"AsChainShape, Simulation and Obligations". The proofs separate
structural chains, observed objects, evidence binding and validator counts.

The cited paper establishes the node-level source theorems. The docstrings below supply
separate mathematical arguments for the engine bridges, not quotations.

Collision transport to the canonical trace is `noCollRun_simTraceAt`
(Growing/Simulation/NoColl). Genesis freshness is proved by tagged roots, not assumed. The
validator count of G1.5 (`convicted_count`) needs no run premise. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape
open Consensus.Model (pubOf)

variable {binding : VoteBinding}

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- Two slashable attestations among the evidence convict their signer. -/
theorem attObj_convicts {A : Set (Model.protoOf (compiled (goldilocks S)) E).Object}
    {a b : FG.Att (Fintype.card V)} (ha : attObj a ∈ A) (hb : attObj b ∈ A)
    (hab : FG.slashable a b) : rho.key a.val ∈ convicted rho.Slashable A := by
  simp only [convicted, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨attObj a, ha, attObj b, hb, ?_, ?_, ?_⟩
  · simp [Model.Run.signerOf, attObj, Model.Obj.signer?, Model.Obj.auth]
  · simp [Model.Run.signerOf, attObj, Model.Obj.signer?, Model.Obj.auth, hab.1]
  · exact (conflictsIff_iff.mp conflicts_iff S.vote _ _ _).mpr ⟨a, b, rfl, rfl, hab⟩

omit [DecidableEq V] in
/-- CLAIMS G1.5's validator-count step:
`conflicts_iff` gives E1/E2 on the two canonical attestation objects; their signed poll keys
are transported by `rho.key`. Its injectivity preserves distinct witnesses in the count.

Paper argument: for each `k ∈ W`, take its witnesses a,b. `slashable a b` includes
`a.val = b.val`; with `a.val = k`, both canonical objects have signer `rho.key k`.
`conflicts_iff` makes their conflict test true, so `rho.Slashable A (rho.key k)` holds.
Thus the finset image of W under the equivalence `rho.key` is contained in `convicted ... A`.
Injectivity gives image cardinality `W.card`; finset cardinal monotonicity gives the bound.
No execution validity, honesty, collision freedom or nonempty-V premise is needed.
Status: proved directly from definitions. -/
theorem convicted_count {A : Set (Model.protoOf (compiled (goldilocks S)) E).Object}
    (W : Finset (Fin (Fintype.card V)))
    (hw : ∀ k ∈ W, ∃ a b : FG.Att (Fintype.card V),
      attObj a ∈ A ∧ attObj b ∈ A ∧ a.val = k ∧ FG.slashable a b) :
    W.card ≤ (convicted rho.Slashable A).card := by
  classical
  have hsub : W.image rho.key ⊆ convicted rho.Slashable A := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, b, ha, hb, hak, hab⟩ := hw k hk
    exact hak ▸ attObj_convicts S rho ha hb hab
  simpa only [Finset.card_image_of_injective W rho.key.injective] using
    Finset.card_le_card hsub

end Consensus.Goldilocks.Simulation

end
