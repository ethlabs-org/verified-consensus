module
public import ConsensusLean.ProtocolBlocks.Proofs.FGSafety.Main
public import ConsensusLean.ProtocolBlocks.Proofs.FGStore.Main
public import ConsensusLean.Instances.Goldilocks.Proofs.ACBase.Main
public import ConsensusLean.ProtocolBlocks.Proofs.ComposeAnyAC.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.OutageSupply
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkFacts
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPointLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.HeadLock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReadTransport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.ReadPoint
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Inclusion
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.AC.Growing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Base
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HonestProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Inclusion
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.SignCalendar
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Accountable
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.QuerySlot
import ConsensusLean.Lemmas.Model.Constant
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SentForward
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationReset
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyPreparationTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedTick
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.SignTick
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CoefficientAdapters
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Confirmed
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Safety
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Members
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageArmingSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedProtection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.OutagePostStop
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.HealthyRunStock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GuardIdle
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Offline
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Occurs
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Dynamic
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Rotation
import ConsensusLean.Instances.Goldilocks.Proofs.TableRule.Main
public import ConsensusLean.Main
import ConsensusLean.Instances.Goldilocks.Proofs.Always.Main
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Continuation.Main
import Mathlib.Data.Fintype.Lattice
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CacheAcceptance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Head
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.SameState
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SignedRow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.CallSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.FinalitySlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.PaymentNonInterference.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlotStartAttest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StateTrace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudget
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.LocalReadPoint.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Nested
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Chain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Convicted
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Finalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Offered
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Submitted
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Steady
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Compose.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Continuation.Main
public import ConsensusLeanLayers.Slots.EpbsContinues
public import ConsensusLeanLayers.Slots.TodayRunContinues
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Dynasty.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.HeadViability.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.LaterProposalRejectsUnavailableFull.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.NextProposalFullAvailable.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.WaitingNoReleaseNoCharge.Main
public import ConsensusLeanLayers.Slots.BlockAgreement
public import ConsensusLeanLayers.Slots.Certified
public import ConsensusLeanLayers.Slots.CertifiedOccurs
public import ConsensusLeanLayers.Slots.EarlyInclusion
public import ConsensusLeanLayers.Slots.EpbsAgreeProof
public import ConsensusLeanLayers.Slots.EpbsIncludes
public import ConsensusLeanLayers.Slots.OutageVotes
public import ConsensusLeanLayers.Slots.SleepyInclusion

@[expose] public section

/-! # Proved Goldilocks milestones (not certified)

The finished Goldilocks milestones, each a theorem whose statement is the milestone definition
itself (`Instances/Goldilocks/Milestones/Statements`), proved by its milestone proof or from the
layered model. None is a Challenge statement (`docs/decisions.md` §"Trusted surface and Challenge
scope"). These named theorems keep each one proved: check.sh step 3b gates their closure (no
unfinished proof, no other axiom), and the pins below fail on a new axiom. -/

-- `#guard_msgs in #print axioms` puts the command off column 0; the pinned messages are longer
-- than 100 columns.
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- Goldilocks M₁, FG safety. -/
theorem Consensus.Goldilocks.FG.fGSafety : Consensus.Goldilocks.FG.FGSafety :=
  Consensus.ProtocolBlocks.FG.fg_safety

/-- Goldilocks FGStore, part 1: one FG store. -/
theorem Consensus.Goldilocks.Store.fGStoreLocal : Consensus.Goldilocks.Store.FGStoreLocal :=
  Consensus.ProtocolBlocks.Store.fg_store_local

/-- Goldilocks ACBase, the AC interface and the AC's foundations. -/
theorem Consensus.Goldilocks.AC.aCBase : Consensus.Goldilocks.AC.ACBase :=
  Consensus.Goldilocks.AC.acBase

/-- Goldilocks ACBase: the AC trace contract gives reachable states. -/
theorem Consensus.Goldilocks.localRunReachable : Consensus.Goldilocks.LocalRunReachable :=
  fun _ _ _ _ _ _ h => Consensus.Goldilocks.localRun_reachable h

/-- Goldilocks Compose/AnyAC: the interface statements (C0.1, C0.3), for any AC. -/
theorem Consensus.Goldilocks.Compose.composeInterfaceStatements :
    Consensus.Goldilocks.Compose.ComposeInterfaceStatements :=
  fun P FGP A => Consensus.ProtocolBlocks.Compose.compose_interface_statements P FGP A .beacon

/-- Goldilocks Compose/AnyAC: the node statements (C0.2, C0.4, C0.5), for any AC. -/
theorem Consensus.Goldilocks.Compose.composeNodeStatements :
    Consensus.Goldilocks.Compose.ComposeNodeStatements :=
  fun P A proposer dg self =>
    Consensus.ProtocolBlocks.Compose.compose_node_statements P A proposer dg self .beacon

/-! Goldilocks Persist: part 1, the run statements (Compose/Run), and part 2, C1.1 and its
corollary (Compose/Persist). -/

/-- Goldilocks Persist: `EventOrder`. -/
theorem Consensus.Goldilocks.Compose.eventOrder : Consensus.Goldilocks.Compose.EventOrder :=
  Consensus.Goldilocks.Compose.event_order

/-- Goldilocks Persist: `ReadyImpliesJoined`. -/
theorem Consensus.Goldilocks.Compose.readyImpliesJoined :
    Consensus.Goldilocks.Compose.ReadyImpliesJoined :=
  Consensus.Goldilocks.Compose.ready_implies_joined

/-- Goldilocks Persist: `ACProjection`. -/
theorem Consensus.Goldilocks.Compose.aCProjection : Consensus.Goldilocks.Compose.ACProjection :=
  Consensus.Goldilocks.Compose.ac_projection

/-- Goldilocks Persist: `FGProjection`. -/
theorem Consensus.Goldilocks.Compose.fGProjection : Consensus.Goldilocks.Compose.FGProjection :=
  Consensus.Goldilocks.Compose.fg_projection

/-- Goldilocks Persist: `GoldilocksACProjection`. -/
theorem Consensus.Goldilocks.Compose.goldilocksACProjection :
    Consensus.Goldilocks.Compose.GoldilocksACProjection :=
  Consensus.Goldilocks.Compose.goldilocks_ac_projection

/-- Goldilocks Persist: `GroupStatesReachable`. -/
theorem Consensus.Goldilocks.Compose.groupStatesReachable :
    Consensus.Goldilocks.Compose.GroupStatesReachable :=
  Consensus.Goldilocks.Compose.group_states_reachable

/-- Goldilocks Persist: `SyncProjection`. -/
theorem Consensus.Goldilocks.Compose.syncProjection : Consensus.Goldilocks.Compose.SyncProjection :=
  Consensus.Goldilocks.Compose.sync_projection

/-- Goldilocks Persist: `JoinedProjection`. -/
theorem Consensus.Goldilocks.Compose.joinedProjection :
    Consensus.Goldilocks.Compose.JoinedProjection :=
  Consensus.Goldilocks.Compose.joined_projection

/-! Goldilocks Healing: G1.9 (b), cache acceptance, under growing faults
(`Healing/Growing/Run`, the growing form of HR.5). -/

/-- Goldilocks Healing: `Growing.CacheAcceptance` (G1.9 (b)). -/
theorem Consensus.Goldilocks.Healing.Growing.cacheAcceptance :
    Consensus.Goldilocks.Healing.Growing.CacheAcceptance :=
  Consensus.Goldilocks.Healing.Growing.cache_acceptance

/-- Two facts about blocks of ePBS with dynasties, which the certified statement does not name. -/
theorem Consensus.EpbsGoldilocks.epbs_blockFacts_statement :
    Consensus.EpbsGoldilocks.EpbsBlockFacts Consensus.Goldilocks.DynastyRule.dynasty :=
  Consensus.EpbsGoldilocks.epbsDynasty_blockFacts

/-- Goldilocks continues after healing. -/
theorem Consensus.Goldilocks.goldilocks_continues_statement :
    Consensus.Goldilocks.GoldilocksContinues :=
  Consensus.Layers.Slots.TodayRun.goldilocksContinues

/-- The hand-over regime of Goldilocks occurs. -/
theorem Consensus.Goldilocks.goldilocks_handover_occurs_statement :
    Consensus.Goldilocks.GoldilocksHandoverOccurs :=
  Consensus.Goldilocks.goldilocks_handover_occurs

/-- ePBS Goldilocks continues after healing. -/
theorem Consensus.EpbsGoldilocks.epbs_continues_statement :
    Consensus.EpbsGoldilocks.EpbsContinues :=
  Consensus.Layers.Slots.EpbsRun.epbsContinues

/-- The hand-over regime of ePBS Goldilocks occurs. -/
theorem Consensus.EpbsGoldilocks.epbs_handover_occurs_statement :
    Consensus.EpbsGoldilocks.EpbsHandoverOccurs :=
  Consensus.EpbsGoldilocks.epbs_handover_occurs

/-! ## Axiom pins -/

/-- Users of ePBS agree on blocks and on payloads. -/
theorem Consensus.EpbsGoldilocks.usersAgree_statement (ep : Consensus.EpbsGoldilocks.EpbsParams)
    (V : Type) [Fintype V] [DecidableEq V] : Consensus.Layers.Slots.EpbsRun.UsersAgree ep V :=
  Consensus.Layers.Slots.EpbsRun.usersAgree ep V

/-- An honest ePBS proposal gets included. -/
theorem Consensus.EpbsGoldilocks.proposalIncluded_statement
    (ep : Consensus.EpbsGoldilocks.EpbsParams) (V : Type) [Fintype V] [DecidableEq V] :
    Consensus.Layers.Slots.EpbsRun.ProposalIncluded ep V :=
  Consensus.Layers.Slots.EpbsRun.proposalIncluded ep V

/-- None of this is up to the payload committee. -/
theorem Consensus.EpbsGoldilocks.notUpToCommittee_statement
    (ep : Consensus.EpbsGoldilocks.EpbsParams) (V : Type) [Fintype V] [DecidableEq V] :
    Consensus.Layers.Slots.EpbsRun.NotUpToCommittee ep V :=
  Consensus.Layers.Slots.EpbsRun.notUpToCommittee ep V

/-- Goldilocks is correct when healthy for every pattern of leaders that comes in time. -/
theorem Consensus.Goldilocks.healthyCorrect_statement
    (S : Consensus.Goldilocks.AsChainShape.Setup)
    (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn) (A : Consensus.Goldilocks.HealthyAssumptions S) :
    Consensus.HealthyCorrect (Consensus.Goldilocks.goldilocksLeaders S)
      (Consensus.Goldilocks.healthyAdvert A) :=
  Consensus.Layers.Slots.goldilocksHealthyCorrect S hq A

/-- info: 'Consensus.Goldilocks.FG.fGSafety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.FG.fGSafety

/-- info: 'Consensus.Goldilocks.Store.fGStoreLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Store.fGStoreLocal

/-- info: 'Consensus.Goldilocks.AC.aCBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.AC.aCBase

/-- info: 'Consensus.Goldilocks.localRunReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.localRunReachable

/-- info: 'Consensus.Goldilocks.Compose.composeInterfaceStatements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.composeInterfaceStatements

/-- info: 'Consensus.Goldilocks.Compose.composeNodeStatements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.composeNodeStatements

/-- info: 'Consensus.Goldilocks.Compose.eventOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.eventOrder

/-- info: 'Consensus.Goldilocks.Compose.readyImpliesJoined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.readyImpliesJoined

/-- info: 'Consensus.Goldilocks.Compose.aCProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.aCProjection

/-- info: 'Consensus.Goldilocks.Compose.fGProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.fGProjection

/-- info: 'Consensus.Goldilocks.Compose.goldilocksACProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.goldilocksACProjection

/-- info: 'Consensus.Goldilocks.Compose.groupStatesReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.groupStatesReachable

/-- info: 'Consensus.Goldilocks.Compose.syncProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.syncProjection

/-- info: 'Consensus.Goldilocks.Compose.joinedProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.joinedProjection

/--
info: 'Consensus.Goldilocks.Healing.Growing.cacheAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Goldilocks.Healing.Growing.cacheAcceptance

/-! The one-run witnesses give the system-level ones. -/

/-- info: 'Consensus.realizable_of_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.realizable_of_occurs

/-- info: 'Consensus.Goldilocks.goldilocks_handover_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.goldilocks_handover_occurs

/-- info: 'Consensus.EpbsGoldilocks.epbs_handover_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.epbs_handover_occurs

/-- info: 'Consensus.EpbsGoldilocks.reqHeads_epbsAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.reqHeads_epbsAC

/-- info: 'Consensus.EpbsGoldilocks.requirements_epbsAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.requirements_epbsAC

/-- info: 'Consensus.EpbsGoldilocks.requirements_from_epbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.requirements_from_epbs

/-- info: 'Consensus.EpbsGoldilocks.fg_projection_epbsAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.fg_projection_epbsAC

/-- info: 'Consensus.EpbsGoldilocks.compose_interface_epbsAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.compose_interface_epbsAC

/-- info: 'Consensus.EpbsGoldilocks.compose_node_epbsAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.compose_node_epbsAC

-- ePBS Goldilocks G4(a), finalized-output safety and accountability.
/-- info: 'Consensus.EpbsGoldilocks.Correct.finalMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.Correct.finalMonotone

/-- info: 'Consensus.EpbsGoldilocks.Correct.nonFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.Correct.nonFraming

/-- info: 'Consensus.EpbsGoldilocks.Correct.finalAccountable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.Correct.finalAccountable

-- ePBS Goldilocks G4(a), correctness with the network service premise proved.
-- ePBS Goldilocks G4(b), the four reads of an honest proposal.
-- ePBS Goldilocks G4(c), payment erasure: a protected statement, proved directly.
/-- info: 'Consensus.EpbsGoldilocks.payment_non_interference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.payment_non_interference

/-- info: 'Consensus.EpbsGoldilocks.nextProposalFullAvailable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.nextProposalFullAvailable

/--
info: 'Consensus.EpbsGoldilocks.laterProposalRejectsUnavailableFull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.laterProposalRejectsUnavailableFull

/-- info: 'Consensus.EpbsGoldilocks.epbsDynasty_blockFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.epbsDynasty_blockFacts

/-- info: 'Consensus.Goldilocks.TableRule.weighted_badProposer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.TableRule.weighted_badProposer

/-- info: 'Consensus.EpbsGoldilocks.waiting_no_release_no_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.waiting_no_release_no_charge

/-! What the layered model proves again (`layers/ConsensusLeanLayers/Slots`). -/

/--
info: 'Consensus.Layers.Slots.sleepy_blocksAgree_stock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.sleepy_blocksAgree_stock

/--
info: 'Consensus.Layers.Slots.healthy_blocksAgree_stock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.healthy_blocksAgree_stock

/--
info: 'Consensus.Layers.Slots.goldilocksHealthyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.goldilocksHealthyCorrect

/--
info: 'Consensus.Layers.Slots.goldilocksFinalTimely' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.goldilocksFinalTimely

/--
info: 'Consensus.Layers.Slots.epbsHealthyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.epbsHealthyCorrect

/--
info: 'Consensus.Layers.Slots.epbsFinalTimely' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.epbsFinalTimely

/--
info: 'Consensus.Layers.Slots.goldilocksHealthyOccur' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.goldilocksHealthyOccur

/--
info: 'Consensus.Layers.Slots.TodayRun.early_inclusion_stock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.early_inclusion_stock

/--
info: 'Consensus.Layers.Slots.TodayRun.sleepy_inclusion_stock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.sleepy_inclusion_stock

/--
info: 'Consensus.Layers.Slots.TodayRun.healed_inclusion_stock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.healed_inclusion_stock

/--
info: 'Consensus.Layers.Slots.votes_keep_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.votes_keep_stable

/--
info: 'Consensus.Layers.Slots.EpbsRun.usersAgree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.EpbsRun.usersAgree

/--
info: 'Consensus.Layers.Slots.EpbsRun.proposalIncluded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.EpbsRun.proposalIncluded

/--
info: 'Consensus.Layers.Slots.EpbsRun.notUpToCommittee' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.EpbsRun.notUpToCommittee

/--
info: 'Consensus.Layers.Slots.TodayRun.goldilocksContinues' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.goldilocksContinues

/--
info: 'Consensus.Layers.Slots.EpbsRun.epbsContinues' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Slots.EpbsRun.epbsContinues

end
