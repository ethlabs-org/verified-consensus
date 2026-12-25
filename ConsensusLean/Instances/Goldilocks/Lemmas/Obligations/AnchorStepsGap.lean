module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.WindowParents
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Confirmed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.ServedBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Supplier
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Replay
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Finalized
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.OperationalReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeCrossing
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.FinalWindow
import ConsensusLean.Lemmas.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

public section

/-! # Goldilocks Obligations: slot arithmetic of the anchor gap

`c` slots after `s` the slot time is `4Δ·c` later (`ts_add_gap`). The anchor steps
at gap `c` are `anchorSteps_gap_delayed_at` (`Growing/Obligations/Healthy/AnchorStepsGap`). -/

namespace Consensus.Goldilocks.Obligations
open AsChainShape Simulation

open AC (ACParams Payload gbar)

variable {sp : ACParams}

/-! ## Arithmetic of the gap -/

/-- `c` slots after `s`, the slot time is `4Δ·c` later. -/
theorem ts_add_gap (s c : Nat) : sp.ts (s + c : Nat) = sp.ts s + 4 * sp.Δ * c := by
  simp only [ACParams.ts]; push_cast; ring

end Consensus.Goldilocks.Obligations

end
