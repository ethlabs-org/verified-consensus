module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Milestones.CorrectProtocol
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion

@[expose] public section

/-! # The guarantees on every valid run of ePBS

The finalized ledger never rolls back, and honest validators are never framed. Two conflicting
finalized reads convict enough validators, unless the run has the L0 excuse. These are statements
about the direct system, not about a compiled chain shape. A payload is available to a node once the
node has received its envelope, so no availability restriction is needed. -/

namespace Consensus.EpbsGoldilocks.Correct

variable (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V]

/-- The direct system, with no restriction of its valid runs. -/
noncomputable abbrev system := epbsSystem ep V

/-- The progress reader reads the external roster and slot selection of the same run. -/
noncomputable abbrev progress := epbsProgress ep V

/-- The finalized ledger cannot roll back from time zero, including across restart.
Like `nested`, this row has no collision escape. -/
def FinalMonotone : Prop :=
  let S := system ep V
  ∀ g, S.schema.output .final = some g → S.HoldsAlways (fun r => (S.trace r).Monotone g 0)

/-- Evidence seen while honest cannot frame a validator still honest at the charge time.
This holds on every valid run without a regime or collision exception. -/
def NonFraming : Prop := (system ep V).HoldsAlways (system ep V).NonFraming

/-- A conflict between honest finalized reads convicts the contract's accountability
fraction on their evidence, unless the run has the L0 excuse. No regime is assumed. -/
def FinalAccountable : Prop :=
  let S := system ep V
  ∀ g, S.schema.output .final = some g →
    S.Holds (fun _ => True) (fun r => S.AccountablySafe r (epbsContract ep).params.α g 0)

end Consensus.EpbsGoldilocks.Correct

end
