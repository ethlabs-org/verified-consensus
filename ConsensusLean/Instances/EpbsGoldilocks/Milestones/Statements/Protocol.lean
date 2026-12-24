module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Milestones.CorrectProtocol
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion

@[expose] public section

/-! # ePBS Goldilocks claims stated with the system-level definition

These statements use `CorrectProtocol` (`Milestones/CorrectProtocol`) or its rows. They are proved,
not certified: the headline `EpbsCorrect` (`Statements/Correct`) uses `Spec/Correct`. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams)

/-- G4(a): the stock correctness statement, on every valid run of the direct family, with no
availability restriction. A payload is available to a node once the node has received its
envelope, so the availability facts the rows use hold on every valid run. -/
def EpbsGoldilocksCorrect : Prop :=
  3 * ep.fgSlots ≤ ep.timeout →
    CorrectProtocol (epbsSystem ep V) (epbsProgress ep V) (epbsContract ep)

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

/-- G4(c) quantifies over all PTC behavior via the two headline claims.
An adversary need not keep a PTC majority honest, and erasure is unconditional. -/
def OracleBoundedPtcImmunity : Prop := EpbsGoldilocksCorrect (V := V) ep ∧
  HonestProposalIncludedConfirmed (V := V) ep ∧ PaymentNonInterference ep

end Consensus.EpbsGoldilocks

end
