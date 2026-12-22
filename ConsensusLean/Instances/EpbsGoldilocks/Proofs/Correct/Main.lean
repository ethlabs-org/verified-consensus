module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Lemmas.Model.OneRun
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Adequate
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Final
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealedSafe
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Laws
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Nested
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.NonFraming
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutagePostWindow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Regime
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Realizable
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepyLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepySafe
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepyRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.EarlySeed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Layer1
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowHeldCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastLockLines
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineScoreSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastWitnessSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOldTreeSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineViableSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastMemSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineReplayCompareSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.LocalReadPoint.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.AnchoredFrames
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ProposalCoverageSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SleepyProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.HealedReadCovers
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.HealDrained
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OpeningHeads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalParentLineRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotRoots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OpeningLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowProposalCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CrossedParent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FinalOpening
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Round
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Assemble the restricted-system theorem once its remaining behaviour rows hold. -/
theorem correct_of_rows (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (healthyLive : HealthyLive ep V)
    (sleepySafe : SleepySafe ep V) (sleepyLive : SleepyLive ep V) (healedSafe : HealedSafe ep V)
    (persists : Persists ep V) : EpbsGoldilocksCorrect (V := V) ep := by
  intro htimeout
  have hfg := ep.two_le_fgSlots
  exact ⟨⟨laws, contractAdmissible hfg htimeout, serves, nonFraming, nested, finalMonotone,
    finalAccountable, healthyLive, sleepySafe, sleepyLive, healedSafe, persists⟩,
    adequate, realizable hfg htimeout⟩

/-- **The Sleepy deadline-cast inputs**, from OH's `deadlineEventsCompatible_sleepy` and the family
suppliers. -/
private theorem sleepyDeadlineCast :
    ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      ACServiceBefore r r.2.horizon → AnchoredFrames r →
      ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      DeadlineCastInputsSubset r i B :=
  have hP := deadlineEventsCompatible_sleepy (ep := ep) (V := V)
  have mem := deadlineCastMem_sleepy_of_compatible hP
  deadlineCast_of_sleepy mem (deadlineCastWitness_sleepy mem) (deadlineOldTree_sleepy mem)
    (deadlineViable_sleepy mem (deadlineEventsCompatible_cast hP))
    (deadlineScoreAgree_sleepy mem (deadlineOldTree_sleepy mem))
    (deadlineReplayCompare_sleepy hP)

section ReadPoints

variable (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (service : RegimeService ep V)
    (localRead : LocalReadPoint ep V) (sleepy : SleepyLayer1Rest ep V)
    (healthy : HealthyReadPoint ep V) (outage : OutageReadPoint ep V)
    (seed : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      EarlySeed r s₀)
    (kept : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot → Q.slot + 1 ≤ N →
      KeptDemotedLockBelow r Q)
    (healAfterReset : ∀ (r : (epbsSystem ep V).Run) g a u z,
      CleanRun r → (∃ avail, Relayed r avail) → DrainedAt ep r g a u z → HealedFrom r u z)
    (unan : ∀ (r : (epbsSystem ep V).Run) g a z, FinalOpeningHeads r g a z)

include nonFraming finalMonotone finalAccountable service localRead sleepy
  healthy outage
  seed kept healAfterReset unan

private theorem correct_of_readPoints_transfer
    (transfer : ∀ (r : (epbsSystem ep V).Run) g a z, ShortHorizonParentTransfer r g a z) :
    EpbsGoldilocksCorrect (V := V) ep := by
  intro htimeout
  have reset := resetHealBudgetSupply_of_rise acHealing_proposal_height
    (acHealing_report_follow_of_earlySeed seed kept)
    (healthyService_of_regime service)
  have line (r : (epbsSystem ep V).Run) g a z := finalOpeningLine_of_heads (unan r g a z)
  have anchorSeed (r : (epbsSystem ep V).Run) g a z : FinalAnchorSeed r g a z := by
    rw [finalAnchorSeed_iff]
    intro j Q i B run
    have hs := finalAnchorSeed_of_suppliers
      (finalAnchorReportCover_of_drained g a z) finalCrossedParent_of_run
      (unan r g a z).supply (finalOpeningOrigin r g a z).supply
      (fun u dr => healAfterReset r g a u z run.1 run.2.1 dr) (line r g a z).supply
    exact (finalAnchorSeed_iff r g a z).mp hs j Q i B run
  exact correct_of_rows nonFraming finalMonotone finalAccountable
    (healthyLive_of_anchor_steps htimeout reset healthy localRead anchorSeed transfer
      finalProposalRows (fun r g a z =>
        finalCloseRows_of_report_cover r (finalAnchorReportCover_of_drained g a z)
          finalCrossedParent_of_run
          (unan r g a z) (line r g a z)))
    (sleepySafe_of (SleepyRowInputs.of_layer1 (sleepyLayer1_of_rest sleepy) service))
    (sleepyLive_of (SleepyRowInputs.of_layer1 (sleepyLayer1_of_rest sleepy) service)
      (sleepyReadInputs_of_sleepy nextSlotCarry_of_sleepy
        sleepyDeadlineCast))
    (healedSafe_of_readPoint htimeout reset healAfterReset healthy localRead)
    (persists_of_outageReadPoint service outage)
    htimeout

/-- Assemble the five AC rows using source HEAD unanimity for both parent-transfer gaps. -/
theorem correct_of_readPoints
    (heads : ∀ (r : (epbsSystem ep V).Run) g a z u i (C : Beacon (Fintype.card V)),
      HealthyRun r g → DrainedAt ep r g a u z → HonestProposal r i C → u ≤ C.slot →
      slotStart r C.slot + 6 * r.1.ΔAC ≤ z → HeadsTargetProposal r C) :
    EpbsGoldilocksCorrect (V := V) ep :=
  correct_of_readPoints_transfer nonFraming finalMonotone finalAccountable service localRead sleepy
    healthy outage
    seed kept healAfterReset unan
    (fun r g a z => finalParentTransfer_of_line r
      (finalGapTwoInputs_of_heads (heads r g a z)) (finalParentLine_of_heads (heads r g a z)))

/-- Assemble the five AC rows using the held parent at the exact gap-two accepting call. -/
theorem correct_of_readPoints_gapTwoParent
    (gapTwo : ∀ (r : (epbsSystem ep V).Run) g a z, FinalGapTwoParent r g a z)
    (parentLine : ∀ (r : (epbsSystem ep V).Run) g a z, FinalParentLine r g a z) :
    EpbsGoldilocksCorrect (V := V) ep :=
  correct_of_readPoints_transfer nonFraming finalMonotone finalAccountable service localRead sleepy
    healthy outage
    seed kept healAfterReset unan
    (fun r g a z => finalParentTransfer_of_gapTwoParent r (gapTwo r g a z) (parentLine r g a z))

end ReadPoints

section ReadPointsWarm

variable (service : RegimeService ep V)

include service

/-- **The five AC rows without the early seed** (the planned replacement of
`correct_of_readPoints`): report_follow from the node-floor window inputs `WarmFloorInputs`, whose
proposer floor is `proposerNodeFloorPrev_of_window` (`warmFloorInputs_of_demoted`, with
the demoted-lock inputs `WarmDemotedInputs` vacuous by `warmDemotedInputs_of_valid`)
(`acHealing_report_follow_of_window_warm_nodeFloor` with the projected FG run `fgLocalRun`, its
window fast-lock carry lane R's `windowFastCarry_of_window_warm`), the heal after a reset from
Joint's `heal_after_reset_of_drained` (no named input), the healed read point's `healed` field
from `healthyReadPoint_healed` (D3's `healedReadCovers_of_drained`), its `proposal` field from
`healthyReadPoint_proposal_of_drained` (no named input), its `finalized` field from the anchor steps
(`healthyReadPoint_finalized_of_anchor_steps`), and source HEAD unanimity for both parent-transfer
gaps from `heads_target_proposal_of_drained` and the opening's HEAD unanimity from
`finalOpeningHeads_of_drained` (no named inputs). The non-framing, finality and local read point
rows are the proved `nonFraming`, `finalMonotone`, `finalAccountable` and `localReadPoint`; the
Sleepy deadline casts are `sleepyDeadlineCast`; the Sleepy layer is `anchoredFrames_of_sleepy`,
`outputProvenance`, `sourceProvenance` and `proposalCoverage_of_sleepy`; outage persistence goes
through B's `outageReadPoint_of_joint` with E's post-window producer
`outage_post_window_carry_and_lines`. -/
theorem correct_of_readPoints_warm : EpbsGoldilocksCorrect (V := V) ep := by
  have healAfterReset : ∀ (r : (epbsSystem ep V).Run) g a u z, CleanRun r →
      (∃ avail, Relayed r avail) → DrainedAt ep r g a u z → HealedFrom r u z :=
    fun r g a u z hc ha hd => heal_after_reset_of_drained r g a u z hc ha hd
  have heads : ∀ (r : (epbsSystem ep V).Run) g a z u i (C : Beacon (Fintype.card V)),
      HealthyRun r g → DrainedAt ep r g a u z → HonestProposal r i C → u ≤ C.slot →
      slotStart r C.slot + 6 * r.1.ΔAC ≤ z → HeadsTargetProposal r C := by
    intro r g a z u i C hh hD hC hu hz
    have : Nonempty V := ⟨r.2.key C.proposer⟩
    obtain ⟨avail, hAdm⟩ := hh.2.1
    exact heads_target_proposal_of_drained hh.1.1 hh.1.2 hD hAdm hC hu
      (by linarith only [hz, r.1.ΔAC_pos])
  have unan (r : (epbsSystem ep V).Run) g a z : FinalOpeningHeads r g a z :=
    finalOpeningHeads_of_drained (r := r) g a z
  have hr : SleepyReadInputs ep V :=
    sleepyReadInputs_of_sleepy nextSlotCarry_of_sleepy sleepyDeadlineCast
  have sleepy : SleepyLayer1Rest ep V := ⟨fun _ h => anchoredFrames_of_sleepy h,
    fun _ clean y i hi => outputProvenance clean y i hi,
    fun _ clean y i p Φ B hy h => sourceProvenance clean y i p Φ B hy h,
    proposalCoverage_of_sleepy hr⟩
  intro htimeout
  have reset := resetHealBudgetSupply_of_rise acHealing_proposal_height
    (acHealing_report_follow_of_window_warm_nodeFloor
      (fun r hn clean => FGProjection.RunCuts.fgLocalRun r hn clean.1 clean.2)
      (fun _ _ _ _ _ _ _ _ => windowFastCarry_of_window_warm)
      (fun _ _ _ hh _ _ _ _ _ _ _ _ hW _ _ =>
        warmFloorInputs_of_demoted hh hW (warmDemotedInputs_of_valid hh.1.1)))
    (healthyService_of_regime service)
  have line (r : (epbsSystem ep V).Run) g a z := finalOpeningLine_of_heads (unan r g a z)
  have anchorSeed (r : (epbsSystem ep V).Run) g a z : FinalAnchorSeed r g a z := by
    rw [finalAnchorSeed_iff]
    intro j Q i B run
    have hs := finalAnchorSeed_of_suppliers
      (finalAnchorReportCover_of_drained g a z) finalCrossedParent_of_run
      (unan r g a z).supply (finalOpeningOrigin r g a z).supply
      (fun u dr => healAfterReset r g a u z run.1 run.2.1 dr) (line r g a z).supply
    exact (finalAnchorSeed_iff r g a z).mp hs j Q i B run
  have transfer (r : (epbsSystem ep V).Run) g a z : ShortHorizonParentTransfer r g a z :=
    finalParentTransfer_of_line r
      (finalGapTwoInputs_of_heads (heads r g a z)) (finalParentLine_of_heads (heads r g a z))
  have rows (r : (epbsSystem ep V).Run) g a z : FinalCloseRows r g a z :=
    finalCloseRows_of_report_cover r (finalAnchorReportCover_of_drained g a z)
      finalCrossedParent_of_run (unan r g a z) (line r g a z)
  have healthy : HealthyReadPoint ep V :=
    ⟨healthyReadPoint_healed healedReadCovers_of_drained, healthyReadPoint_proposal_of_drained,
      healthyReadPoint_finalized_of_anchor_steps reset anchorSeed transfer finalProposalRows rows⟩
  exact correct_of_rows nonFraming finalMonotone finalAccountable
    (healthyLive_of_anchor_steps htimeout reset healthy localReadPoint anchorSeed transfer
      finalProposalRows rows)
    (sleepySafe_of (SleepyRowInputs.of_layer1 (sleepyLayer1_of_rest sleepy) service))
    (sleepyLive_of (SleepyRowInputs.of_layer1 (sleepyLayer1_of_rest sleepy) service) hr)
    (healedSafe_of_readPoint htimeout reset healAfterReset healthy localReadPoint)
    (persists_of_outageReadPoint service (outageReadPoint_of_joint
      outage_post_window_carry_and_lines))
    htimeout

end ReadPointsWarm

/-- **ePBS Goldilocks is correct** (G4(a)): `correct_of_readPoints_warm` on the network service
premise, which holds of every valid run (`regimeService_of_valid`). -/
theorem correct_of_valid : EpbsGoldilocksCorrect (V := V) ep :=
  correct_of_readPoints_warm regimeService_of_valid

/-- The availability-free rows on the unrestricted system. -/
theorem safety_unrestricted : EpbsSafetyUnrestricted (V := V) ep :=
  ⟨laws_unrestricted, nonFraming_unrestricted, nested_unrestricted, finalMonotone_unrestricted,
    finalAccountable_unrestricted⟩

/-! ### The headline, on single runs -/

/-- The leaders name the committee the protocol declares. -/
theorem epbsLeaders_observes : (epbsLeaders ep).Observes := fun _ _ => rfl

theorem epbsLeaders_progress : epbsProgress ep V = (epbsLeaders ep).progress V :=
  Model.Leaders.progress_eq fun π _ _ _ _ _ => by cases π <;> rfl

/-- **The one-run form of the headline is the system-level one**: the family is correct, with
regimes that occur, exactly when it is a `CorrectProtocol` at `epbsContract ep`, at every finite
validator type. -/
theorem correct_iff_system :
    (Correct (epbsLeaders ep) (epbsAdvert ep) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], (epbsAdvert ep).params.Room (Fintype.card V) →
        Occurs (epbsLeaders ep) (epbsAdvert ep) (regimes (epbsLeaders ep) (epbsAdvert ep)) V) ↔
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      CorrectProtocol (epbsSystem ep V) (epbsProgress ep V) (epbsContract ep) := by
  simp only [epbsLeaders_progress]
  exact Consensus.correct_iff_system epbsLeaders_observes

/-- The stock fractions are optimal. -/
theorem optimalFaultTolerance : (epbsAdvert ep).params.OptimalFaultTolerance := ⟨rfl, rfl, rfl⟩

/-- **ePBS Goldilocks is correct**, on single runs: `correct_of_valid` and `safety_unrestricted`
carried over by `Correct.of_system`, `occurs_of_realizable` and `runTable_unconditional`. -/
theorem correct_all : EpbsGoldilocksCorrectAll := fun ep => by
  refine ⟨optimalFaultTolerance, fun V _ _ _ rho hv => ?_, fun ht => ?_⟩
  · obtain ⟨-, hn, hs, hm, ha⟩ := safety_unrestricted (V := V) (ep := ep)
    exact runTable_unconditional (O := epbsSchema) (F := epbsFamily ep) (L := epbsLeaders ep)
      (K := epbsAdvert ep) hn hs hm ha rho hv
  · have h : ∀ (V : Type) [Fintype V] [DecidableEq V],
        CorrectProtocol (Model.sysOf epbsSchema (epbsFamily ep) V) ((epbsLeaders ep).progress V)
          (epbsAdvert ep).contract := fun V _ _ => by
      rw [← epbsLeaders_progress]; exact correct_of_valid (V := V) (ep := ep) ht
    have hc : Correct (epbsLeaders ep) (epbsAdvert ep) := .of_system epbsLeaders_observes h
    exact ⟨hc, fun V _ _ hr => occurs_of_realizable epbsLeaders_observes ((h V).realizable hr),
      fun _ _ _ _ _ hs => hc.with_excuses hs⟩

open Classical in
private theorem healthyCommittee {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    [Nonempty V] {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hg : g ≤ 4 * r.1.ΔAC * σ) : CommitteeHonestHalf r σ := by
  rw [committeeHonestHalf_iff]
  intro s hs ht
  have hΔ := r.1.ΔAC_pos
  have hσs : 4 * r.1.ΔAC * (σ : Int) ≤ 4 * r.1.ΔAC * s :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by linarith)
  have h0 : (0 : Int) ≤ 4 * r.1.ΔAC * s := by positivity
  have hK := hH.2.2.2 (4 * r.1.ΔAC * s) (max_le (hg.trans hσs) h0) ht
  have hsel : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env ((epbsProgress ep V).ext r)
      (4 * r.1.ΔAC * s) = (r.2.sel (.c1 s)).map r.2.key.toEmbedding := by
    change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) _ = _
    simp only [Model.sysExternal]
    have hp : (Model.protoOf (epbsFamily ep) r.1).participationRole (4 * r.1.ΔAC * s) =
        some (Role.c1 s) := by
      change some (Role.c1 ((4 * r.1.ΔAC * s) / (4 * r.1.ΔAC)).toNat) = _
      rw [Int.mul_ediv_cancel_left _ (by linarith : 4 * r.1.ΔAC ≠ 0), Int.toNat_natCast]
    rw [hp]
  have hβ : (epbsContract ep).params.βK = 1 / 2 := rfl
  rw [hsel, hβ] at hK
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min Fintype.card_pos ep.headSeats_pos)
  change (_ → ((r.2.point.faultyAt r.2.horizon ∩ _).card : ℚ) < _) at hK
  have hK := hK hne.map
  have hf : (r.2.point.faultyAt r.2.horizon ∩ (r.2.sel (.c1 s)).map r.2.key.toEmbedding).card =
      ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_map, Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro k _
    simp [EnvPoint.HonestAt]
  rw [hf, Finset.card_map, hcard] at hK
  have hK' : (2 : ℚ) * ((r.2.sel (.c1 s)).filter
      fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
      (min (Fintype.card V) ep.headSeats : Nat) := by linarith only [hK]
  exact_mod_cast hK'

private theorem healthyCastFrame {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {b : Beacon (Fintype.card V)}
    (hP : Proposed ep r i b) (hbH : b ∈ HonestBlocks r)
    {w : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r w j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hext : Extends q.frame ⟨b.root, .pending⟩ a.target) :
    (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
      Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree := by
  obtain ⟨A, -, hslot, -, -, hinj, -, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast r hv hq ha
  obtain ⟨ev, hev, ht⟩ := cast_event r hv hq ha
  have ht0 : 0 ≤ q.time := ht ▸ (hv.in_horizon _ (List.mem_of_getElem? hev)).1
  refine ⟨?_, hinj, ?_⟩
  · intro B hB
    have hBs := cast_frame_slot_le hv hq ha B hB
    exact (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w j)) ht0 B.slot).2
      (hslot ▸ (by exact_mod_cast hBs))
  · have hF := cast_frame_F_mem r hv hq ha
    obtain ⟨D, hD, hDr⟩ := tryHead_target_root A q.frame q.time self hF e he a hem
    obtain ⟨C, hC, hCr⟩ := root_of_extends_left ⟨D, hD, hDr⟩ hext
    obtain ⟨st, -, -, hf, -, hhi, -⟩ := Family.castStore_in_cut hq ha
    rw [hf] at hC
    obtain ⟨X, hX, rfl⟩ := hC
    have hXb : X = b := (heldBlocks_coherent hv hnc).1
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hhi hX.1⟩) (honestBlocks_subset_held hbH) hCr
    subst X
    have hbe : eraseBlock b = b := by
      obtain ⟨-, -, -, it, -, -, hbit⟩ := hP
      rw [hbit]; rfl
    rw [hf]
    exact ⟨b, hX, hbe⟩

private theorem healthyPromptBallots {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {b : Beacon (Fintype.card V)}
    (hP : Proposed ep r i b) (hb : b ∈ HonestBlocks r) {den : Nat} (hden : 1 ≤ den)
    (hB : HealthyBatch ep r b.slot den ⟨b.root, .pending⟩)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon) :
    (∀ a j, EmittedAt r a j → a.slot = b.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target.root = b.root) ∧
    ∃ a j, EmittedAt r a j ∧ a.slot = b.slot ∧ a.target.root = b.root ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC := by
  classical
  have hΔ := r.1.ΔAC_pos
  have hFrame : ∀ (w : V) j, ∀ q ∈ Reads.talliesAt r w j, q.kind = .voter →
      (∃ a : HeadVote (Fintype.card V), q.emittedHead = some a ∧ a.slot = b.slot ∧
        Extends q.frame ⟨b.root, .pending⟩ a.target) → r.2.point.HonestAt w q.time →
      (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
        Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree := by
    intro w j q hq _ hcast _
    obtain ⟨a, ha, -, hext⟩ := hcast
    exact healthyCastFrame hv hnc hP hb (w := w) (j := j) hq ha hext
  have hRoot : ∀ a j, EmittedAt r a j → a.slot = b.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target.root = b.root :=
    fun _ _ ha hs hh => healthyBallot_root hv hB hH hFrame ha hh (hs ▸ emittedAt_seated hv ha) hs
  refine ⟨hRoot, ?_⟩
  let seats := (r.2.sel (.c1 b.slot)).map r.2.key.toEmbedding
  have hfb : den * (seats ∩ r.2.point.faultyAt r.2.horizon).card < seats.card := hB.1
  have hne : (seats \ r.2.point.faultyAt r.2.horizon).Nonempty := by
    by_contra! h
    rw [Finset.inter_eq_left.mpr (Finset.sdiff_eq_empty_iff_subset.mp h)] at hfb
    exact (not_lt_of_ge (Nat.le_mul_of_pos_left _ hden)) hfb
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hk, hhon⟩ := Finset.mem_sdiff.mp hw
  change w ∈ (r.2.sel (.c1 b.slot)).map r.2.key.toEmbedding at hk
  obtain ⟨k, hks, rfl⟩ := Finset.mem_map.mp hk
  obtain ⟨j, _, _, a, -, hu, -, -, -, -, hka, has, q, hq, -, he, hqu, -, -⟩ :=
    hB.2 k hks (fun hf => hhon (r.2.point.faultyAt_mono hH hf))
  have hhonq : r.2.point.HonestAt (r.2.key k) q.time := by
    rw [hqu]
    exact fun hf => hhon (r.2.point.faultyAt_mono (by linarith) hf)
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨q, hka ▸ hq, he, hka ▸ hhonq⟩
  have hr := hRoot a j ha has (hka ▸ hhon)
  have haj : r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC :=
    has ▸ (emittedAt_time hv ha).2
  exact ⟨a, j, ha, has, hr, haj⟩

/-- The drain gives the healed proposal margin at every covered read from six delays on. -/
theorem healthyBeacon : Batch.HealthyBeacon (V := V) ep := by
  dsimp only [Batch.HealthyBeacon]
  intro r hv hnc i b hP hready z hz hDr hprop v hread
  obtain ⟨g, a, hw⟩ := hDr
  have hd := drainedAt_of_window hv hnc hw
  apply onChain_of_runExtends ⟨hv, hnc⟩ hP hread
  refine healthyReadPoint_proposal_of_drained r g a i b z ⟨hv, hnc⟩ ⟨_, relayed_of_valid hv⟩
    ⟨hP, hprop⟩ ?_ hd ?_ v z ?_ le_rfl hread
  · rw [proposed_evtTime hP]; exact hready
  · rw [proposed_evtTime hP]; linarith only [gst_margin_of_drained hd, r.1.ΔAC_pos]
  · rw [proposed_evtTime hP]; exact hz

/-- The reset signature supplies the seed. A prompt ballot for the proposal carries it,
so the seed's PENDING node is already on the proposal's line without a proposer walk premise. -/
private theorem seedCarry_of_openingBallot {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR z : Time} {b : Beacon (Fintype.card V)}
    (hD : DrainedAt ep r g aR b.slot z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {c : HeadVote (Fintype.card V)} {k : Nat} (hc : EmittedAt r c k) (hcs : c.slot = b.slot)
    (hcr : c.target.root = b.root) (hcz : r.2.cutTime (k + 1) ≤ z) :
    SeedCarry r (resetHeight r g) (b.slot - ep.k) b := by
  obtain ⟨y, i, att, hy, hs, hah, hia⟩ := hD.2.2.2.1.2.1.1
  obtain ⟨l, hL, hls, -⟩ := highLock_of_signAt hv hnc hD hF hs hy (by omega)
  have hi : i < r.2.events.length := by obtain ⟨_, hi, _⟩ := hs; exact hi
  have hiz : evtTime r i ≤ z := hia ▸ hD.2.2.2.1.2.2.1
  have hbz : slotStart r b.slot ≤ z := hcs ▸ (emittedAt_time hv hc).1.trans hcz
  have hd := hD.2.2.2.2.1
  unfold drainTime at hd
  rw [hia] at hls
  have hcarry := highCarry_of_drained hv hnc hD hF hK l (i + 1) hL hi hiz
  have hbind := honestChildBinds hv hnc
  obtain ⟨R, hR, hRr, T, _, hTr, hRT⟩ := ballotAbove_iff.mp (hcarry c k hc hcz (by omega))
  refine seedCarry_iff.mpr ⟨⟨l.target.root, .pending⟩, (highLock_iff.mp hL).2, ?_, ?_⟩
  · rw [← hRr, ← hcr, ← hTr]
    exact runExtends_pending_of_anc hbind hR hRT .pending
  · intro d j hj _ _ hds hjt
    obtain ⟨P, hP, hPr, U, _, hUr, hPU⟩ :=
      ballotAbove_iff.mp (hcarry d j hj (hjt.le.trans hbz) (by omega))
    have h := runExtends_pending_of_anc hbind hP hPU d.target.status
    rw [hPr, hUr] at h
    exact h

/-- The early optimistic beacon read is independent of the five correctness rows. -/
theorem optimisticBeacon : Batch.OptimisticBeacon (V := V) ep := by
  classical
  intro r hv hnc i b hP _ _ _ hB hRD hprop v hRR hAJ
  have hadm := relayed_of_valid hv
  obtain ⟨g, aR, hWindow, -⟩ := hRD
  have hD := drainedAt_of_window hv hnc hWindow
  have : Nonempty V := ⟨v⟩
  have hΔ := r.1.ΔAC_pos
  have hs := proposed_slot_pos hP
  have hb := honestBlocks_of_proposal_held hv ⟨hP, hprop⟩
    (proposal_held_after hv hnc ⟨hP, hprop⟩ hs)
  obtain ⟨hRoot, c, k, hc, hcs, hcr, hck⟩ :=
    healthyPromptBallots hv hnc hP hb (by decide) hB hRR.2.1
  have hF := healthyCommittee hv hD.2.2.1 (g_le_floor g _ (by linarith))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  have hcz : r.2.cutTime (k + 1) ≤ 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC := by linarith
  have hA := attSourcedByLock_of_drained hv hnc hD
  have hseed := seedCarry_of_openingBallot hv hnc hD hF hK hc hcs hcr hcz
  have hti := Proposed.evtTime_eq_slotStart hP
  obtain ⟨q, hq, _, hqa⟩ := post_snapshot_event_of_reset hD.2.2.2.1.2.1
    (resetCut_lt_of_isReset hD.2.2.2.1.2.1)
  have haR := (evtTime_nonneg hv q).trans hqa
  have hbefore : aR < slotStart r b.slot :=
    (slotStart_drain_bounds (r := r) (ep := ep) haR).1.trans_le
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hD.2.2.2.2.1) (by positivity))
  have hqi : q < i := lt_of_evtTime_lt hv hq (hti.symm ▸ hqa.trans_lt hbefore)
  have hy : r.2.point.HonestAt (r.2.key b.proposer) (evtTime r i) := by
    rw [hti]
    exact fun hf => hprop (r.2.point.faultyAt_mono (le_add_of_nonneg_right hΔ.le) hf)
  have hi := (List.getElem?_eq_some_iff.mp hP.1).1
  have hcut : HonestCut r (r.2.key b.proposer) i :=
    ⟨hi.le, honestAt_of_le (cutTime_le hv (Nat.le_succ i) hi) hy⟩
  have hz : slotStart r b.slot ≤ slotStart r b.slot + 2 * r.1.ΔAC :=
    le_add_of_nonneg_right (by positivity)
  have hFLC := fastLocksComparable_of_drained_run hv hnc hD hadm hP
    (show b.slot = b.slot - 1 + 1 by omega) (show i = i - 1 + 1 by omega) hb hcut hy (hti.symm ▸ hz)
  let m := ((epbsSystem ep V).trace r).endCut (slotStart r b.slot - 1)
  have hm : m ≤ r.2.events.length := Nat.findGreatest_le _
  have hmC : r.2.cutTime m < slotStart r b.slot := by
    by_cases hm0 : m = 0
    · rw [hm0]
      exact Int.mul_pos (by positivity) (show (0 : Int) < b.slot by omega)
    · have ht : r.2.cutTime m ≤ slotStart r b.slot - 1 :=
        Nat.findGreatest_of_ne_zero rfl hm0
      exact ht.trans_lt (sub_lt_self _ (by decide))
  have slow : ∀ l ∈ (Reads.atCut r v m).node.ac.locks, l.fast = false → b.slot ≤ l.expiry →
      NodesComparable r ⟨b.root, .pending⟩ l.target := by
    intro l hl hf he
    have hlt := lock_slot_lt_of_cut hv hm hmC hl
    by_cases hgap : l.slot + 2 ≤ b.slot
    · have hExp := Family.lockExpiry_atCut r v m l hl
      change l.expiry ≤ l.slot + ep.k at hExp
      have hDrain := hD.2.2.2.2.1
      unfold drainTime at hDrain
      have hRead := (sub_le_self (slotStart r b.slot) (by decide : (0 : Time) ≤ 1)).trans hz
      have hsrc : SourceLock r (b.slot - ep.k) l m := sourceLock_iff.mpr
        (Or.inr ⟨hm, v, readAt_honest hRR hRead, hl, by omega⟩)
      exact nodesComparable_iff.mpr (Or.inr (slowLock_runExtends_proposal_of_ballotCarry
        hv hnc ⟨hP, hprop⟩ hD hsrc (hmC.le.trans hz) hf (by omega) hgap hadm
        (hti.symm ▸ hz) hmC hseed))
    · exact (no_prevSlot_slowLock hv hm (hmC.trans_le hz) hl hf (by omega)).elim
  obtain ⟨hfb, hPH⟩ := hB
  let Hn := (r.2.sel (.c1 b.slot)).filter
    (fun k => r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
  have hFault := honestSeats_fault hfb hRR.2.1
  have hHne : Hn.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    change 4 * (r.2.sel (.c1 b.slot) \ Hn).card < (r.2.sel (.c1 b.slot)).card at hFault
    rw [he, Finset.sdiff_empty] at hFault
    omega
  suffices hline : ∀ u, 4 * r.1.ΔAC * b.slot ≤ u → u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC →
      HonestTargetsOnLineBefore r (resetHeight r g) b (((epbsSystem ep V).trace r).endCut u) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        resetHeight r g + 1 ≤ ((localAt ep r v u).node.fg.σ b.root).h) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b) by
    exact optimisticBeacon_read hv (honestBlocks_rootInj hv hnc) hb v Hn hs
      (Finset.filter_subset _ _) hFault (sel_c1_card hv b.slot)
      (fun k hk => (Finset.mem_filter.mp hk).2) hHne hPH hAJ
      (window_arrivals hv (honestBlocks_rootInj hv hnc) hb hPH hRR Hn (Finset.filter_subset _ _)
        fun k hk => (Finset.mem_filter.mp hk).2)
      hFLC (readAt_honest hRR (by linarith)) slow hD
      (fun u h₀ h₁ => (hline u h₀ h₁).2.2)
      fun u h₀ h₁ => ⟨readAt_honest hRR (by linarith), readAt_honestRead hRR hAJ h₀ h₁,
        readAt_slot hv hRR hAJ h₀ h₁, (hline u h₀ h₁).1, (hline u h₀ h₁).2.1,
        fun Y hY => (readAt_store_slot hv h₁ Y hY).trans (Nat.le_succ _)⟩
  intro u hu₀ hu₁
  have hvoted := lineVotedBy_iff.mpr ⟨c, k, hc, hcz, hcs.ge,
    ballotAbove_iff.mpr ⟨b, hb, rfl, b, hb, hcr.symm, .refl⟩⟩
  let j := ((epbsSystem ep V).trace r).endCut u
  have hj : j ≤ r.2.events.length := Nat.findGreatest_le _
  have hjt : r.2.cutTime j ≤ u := by
    by_cases hz : j = 0
    · rw [hz]; exact (by positivity : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot).trans hu₀
    · exact Nat.findGreatest_of_ne_zero rfl hz
  have hlines l n (hn : n ≤ j)
      (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n) :
      RootsComparable r l.target.root b.root := by
    refine rootsComparable_high hv hnc hD hb hF hK hvoted hl (hn.trans hj)
      ((cutTime_le hv hn hj).trans (hjt.trans hu₁.le)) ?_
    intro d m hd hdh hm hds B hB hBr
    have hmt := (cutTime_le hv (by omega : m + 1 ≤ j) hj).trans hjt
    have hs : d.slot = b.slot := by
      by_contra h
      have hnext : (4 * r.1.ΔAC * (b.slot + 1 : Nat) : Time) ≤ 4 * r.1.ΔAC * d.slot :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (show b.slot + 1 ≤ d.slot by omega))
          (by linarith)
      push_cast at hnext
      linarith [(emittedAt_time hv hd).1]
    have hBb := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hB)
      (honestBlocks_subset_held hb) (hBr.trans (hRoot d m hd hs hdh))
    subst B
    exact Or.inl .refl
  have hh : b ∈ (Reads.atCut r v j).node.fg.tree → _ :=
    hHigh_of_drained hv hnc hD hF hK hc hcz hcs.ge hb hcr
  refine ⟨honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc) hA hlines, hh, ?_⟩
  intro hheld
  have hvj := readAt_honest hRR hu₁.le
  exact finalized_anc_candidate hv hnc hD hA hj hvj hheld (by have := hh hheld; omega)
    hj hvj hlines hheld (fun B hB => (readAt_store_slot hv hu₁ B hB).trans (Nat.le_succ _))

end Consensus.EpbsGoldilocks.Correct

end
