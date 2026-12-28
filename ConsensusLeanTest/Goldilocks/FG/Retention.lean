module
public import ConsensusLeanTest.Goldilocks.FG.FinalityGate
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
@[expose] public section

/-! # Witness and rejection for `FG.Retention` (G0.9)

`FinalityGate`'s control block `B'` is accepted on `σP` with the state `σ₁`: height `3`, `(2, 1)`
justified and not finalized, with the two votes of `0` and `1` for it, one short of a quorum
(`n = 4`, `q = 3`, `δ_t = 2`). Labelled by kind (CONTRIBUTING "Statements"):

* (a) `retention_premises`: the empty block `B₀` of slot `4` times out height `3`, so its state `σ₂`
  is at height `4` with the same justification. `retention_applies` is `FG.retention`'s conclusion
  there: both votes stay counted. They count towards a later finalization: on `σ₂`, the older vote
  of validator `2` with the pair `(2, 1)` completes the quorum (`older_vote_finalizes`).
* (r) `retention_needs_justification_stays`: the block `B₂` has validator `2`'s vote with the pair
  `(2, 1)`, finalizes `(2, 1)` and justifies height `3`; the votes to finalize start again, so the
  conclusion fails. -/

namespace Consensus.Goldilocks.FG.RetentionWitnessA

open FaultyWitness FinalityGateWitness

/-- The chain of `σ₁`. -/
def c₁ : List (FGBlock 4) := chainA.take 2 ++ [B']

/-- The chain state after `B'`. -/
def σ₁ : ChainState 4 := (gp4.chainState c₁).get (by decide +kernel)

theorem chainState_σ₁ : gp4.chainState c₁ = some σ₁ := (Option.some_get _).symm

/-- An empty block of slot `4` on `σ₁`. -/
def B₀ : FGBlock 4 := ⟨4, 4, 0, [], 0⟩

/-- The state after `B₀`. -/
def σ₂ : ChainState 4 := (gp4.stateTransition σ₁ B₀).get (by decide +kernel)

theorem stateTransition_B₀ : gp4.stateTransition σ₁ B₀ = some σ₂ := (Option.some_get _).symm

/-- A block of slot `4` on `σ₁` with validator `2`'s target vote for the entry `(3, 2)` and the
finality pair `(2, 1)`. -/
def B₂ : FGBlock 4 := ⟨5, 4, 0, [tv 2 3 2 (some (2, 1))], 0⟩

/-- The state after `B₂`. -/
def σ₃ : ChainState 4 := (gp4.stateTransition σ₁ B₂).get (by decide +kernel)

theorem stateTransition_B₂ : gp4.stateTransition σ₁ B₂ = some σ₃ := (Option.some_get _).symm

/-- The states read off: `σ₁` at height `3` with two votes for `(2, 1)`; `σ₂` at height `4` with
the same justification and votes; `σ₃` at height `4` has finalized `(2, 1)` and has no vote yet for
its new justification `(3, 2)`. -/
theorem states :
    σ₁.h = 3 ∧ σ₁.hF = 1 ∧ σ₁.pending = some (2, 1) ∧ σ₁.fin = {0, 1} ∧
      σ₂.h = 4 ∧ σ₂.hF = 1 ∧ σ₂.pending = some (2, 1) ∧ σ₂.fin = {0, 1} ∧
      σ₃.h = 4 ∧ σ₃.hF = 2 ∧ σ₃.pending = some (3, 2) ∧ σ₃.fin = ∅ := by
  decide +kernel

/-- (a) The premises of `Retention` hold together for `c₁`, `σ₁`, `B₀`, `σ₂`. -/
theorem retention_premises :
    gp4.chainState c₁ = some σ₁ ∧ gp4.stateTransition σ₁ B₀ = some σ₂ ∧ σ₂.hj = σ₁.hj :=
  ⟨chainState_σ₁, stateTransition_B₀, by decide +kernel⟩

/-- `FG.retention` applied to the witness: the votes of `0` and `1` stay counted. -/
theorem retention_applies : ({0, 1} : Finset (Fin 4)) ⊆ σ₂.fin := by
  obtain ⟨h₁, h₂, h₃⟩ := retention_premises
  exact states.2.2.2.1 ▸ FG.retention gp4 _ σ₁ σ₂ B₀ h₁ h₂ h₃

/-- The kept votes count: on `σ₂`, an older vote of validator `2` finalizes `(2, 1)`. -/
theorem older_vote_finalizes :
    (gp4.stateTransition σ₂ ⟨6, 5, 0, [tv 2 3 2 (some (2, 1))], 0⟩).map (fun σ => (σ.F, σ.hF)) =
      some (1, 2) := by
  decide +kernel

/-- (r) **The justification premise is needed.** On `σ₁` and `B₂`, every premise but
`σ₃.hj = σ₁.hj` holds, and the counted votes are gone after `B₂`. -/
theorem retention_needs_justification_stays :
    gp4.chainState c₁ = some σ₁ ∧ gp4.stateTransition σ₁ B₂ = some σ₃ ∧ σ₃.hj ≠ σ₁.hj ∧
      ¬ σ₁.fin ⊆ σ₃.fin :=
  ⟨chainState_σ₁, stateTransition_B₂, by decide +kernel, by decide +kernel⟩

end Consensus.Goldilocks.FG.RetentionWitnessA

end
