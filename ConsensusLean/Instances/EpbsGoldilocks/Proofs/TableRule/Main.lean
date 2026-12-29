module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.TableRule.Epbs
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Effective
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.ChangesOccur
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Fresh
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CoefficientAdapters
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Offered
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Submitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Head
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.SameState
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Replay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.OccursIf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Quiet
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.FinalitySlot
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlotStartAttest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StateTrace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Honest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SignedRow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.CallSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudget
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.LocalReadPoint.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Nested
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Chain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Continuation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Convicted
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Finalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Steady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.GoodSlotsOccur
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit

public section

/-! # ePBS Goldilocks is correct with every policy that hands over and settles

A policy supplies the same two facts about chains as for Goldilocks. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule

variable {M : Mechanism} {r : Nat}

/-- **The two facts about blocks**, for every mechanism that never takes a change back. -/
theorem epbs_blockFacts (hM : M.Forward) : EpbsBlockFacts M :=
  ⟨hM, fun _ _ _ _ hn _ rho _ hg v i => epbs_read rho hn hg v i⟩

end Consensus.EpbsGoldilocks
end
