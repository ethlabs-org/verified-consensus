module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Milestones.CorrectProtocol
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct

@[expose] public section

/-! # ePBS Goldilocks claims stated with the system-level definition

These statements use the rows of `CorrectProtocol` (`Milestones/CorrectProtocol`). They are proved,
not certified: the headline `EpbsCorrect` (`Statements/Correct`) uses `Spec/Correct`. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams)

/-- The always and any-network rows of `Behaviour` on every valid run of the direct family, for
every parameter set, including those outside G4(a)'s timeout bound: the laws, non-framing,
nesting of the provided outputs, final monotonicity from time zero, and accountable safety of the
final output up to the L0 excuse. -/
def EpbsSafetyUnrestricted : Prop :=
  let S := epbsSystem ep V
  S.Laws ∧
  S.HoldsAlways S.NonFraming ∧
  (∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → S.schema.output c₁ = some g₁ →
    S.schema.output c₂ = some g₂ → S.HoldsAlways (fun r => (S.trace r).Nested g₁ g₂)) ∧
  (∀ g, S.schema.output .final = some g → S.HoldsAlways (fun r => (S.trace r).Monotone g 0)) ∧
  (∀ g, S.schema.output .final = some g →
    S.Holds (fun _ => True) (fun r => S.AccountablySafe r (epbsContract ep).params.α g 0))

/-- G4(a) without its liveness: the rows of `CorrectProtocol` that hold whatever the builders and
the payload committees do, on every valid run of the direct family. Liveness needs good slots, so it
is a part of the headline alone (`EpbsCorrect`). A payload is available to a node once the node has
received its envelope, so the rows need no availability restriction. -/
def EpbsGoldilocksSafe : Prop :=
  3 * ep.fgSlots ≤ ep.timeout →
    Correct.ContractAdmissible ep ∧ Correct.Serves ∧ EpbsSafetyUnrestricted (V := V) ep ∧
      Correct.SleepySafe ep V ∧ Correct.HealedSafe ep V ∧ Correct.Persists ep V ∧
      Correct.Adequate ep V ∧ Correct.Realizable ep V

/-- G4(c) quantifies over all PTC behavior via the two headline claims.
An adversary need not keep a PTC majority honest, and erasure is unconditional. -/
def OracleBoundedPtcImmunity : Prop := EpbsGoldilocksSafe (V := V) ep ∧
  HonestProposalIncludedConfirmed (V := V) ep ∧ PaymentNonInterference ep

end Consensus.EpbsGoldilocks

end
