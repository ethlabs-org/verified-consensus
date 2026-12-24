module
public import ConsensusLean.Milestones.System
public import ConsensusLean.Milestones.Progress
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! # The ePBS contract of the system-level definition

The numbers and leader patterns of `epbsAdvert ep`, as the contract that the proofs over an abstract
system read. -/

namespace Consensus.EpbsGoldilocks
open Blocks

/-- The stock four-delay contract, indexed by positive outer gap: the numbers and the patterns of
`epbsAdvert ep`. -/
def epbsContract (ep : EpbsParams) : Contract ProgressReq where
  Idx := ℕ+
  idx_nonempty := inferInstance
  params := (epbsAdvert ep).params
  progress := fun cap X => .recur ((epbsAdvert ep).progress cap X)

end Consensus.EpbsGoldilocks

end
