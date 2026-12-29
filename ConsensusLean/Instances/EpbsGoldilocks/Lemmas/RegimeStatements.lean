module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Milestones.TimelyLeaders
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.FinalWindow

public section

/-! # The internal statements of ePBS, for any quorum rule

The statements that the regime proofs share. They take the premises of `Lemmas/RegimePremises` in
place of the trusted regimes. At the stock rule the regimes give these premises
(`Lemmas/StockStatements`). -/

namespace Consensus.EpbsGoldilocks
open Goldilocks FGProjection.RunCuts

section Window
open Blocks
variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- The run is **led in time** from its ready point on, for windows of `L` slots that start in every
`X` slots: the honest, ready proposers of each window come in time for votes that need `fgSlots`
slots (`Blocks.LedInTime`). One is in the first slot; one directly before the last slot does not
count; the others may be anywhere in the window. -/
abbrev RunLedInTime (r : (epbsSystem ep V).Run) (L : Nat) (X : ℕ+) (g : Time) : Prop :=
  LedInTime r.2.point r.2.key (fun s => r.2.sel (.proposer s))
    ⟨4 * r.1.ΔAC, Int.mul_pos (by decide) r.1.ΔAC_pos⟩ ep.fgSlots ep.timeout L X 1
    ((epbsSystem ep V).cDur (epbsContract ep) r) ((epbsSystem ep V).ready (epbsContract ep) g r)
    r.2.horizon

end Window

namespace AnyRule

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

end AnyRule

end Consensus.EpbsGoldilocks

end
