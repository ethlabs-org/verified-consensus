module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Batch.SleepyBeacon
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Batch.OptimisticFull
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Batch.RegularFull
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.PaymentNonInterference.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Regime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SleepyProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.AnchoredFrames
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Layer1
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ProposalCoverageSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastMemSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastWitnessSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOldTreeSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineViableSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineScoreSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineReplayCompareSleepy

/-! # G4(b): the four reads of an honest proposal

The rows of `Milestones/Statements/Batch.lean`, proved on every valid excuse-free run. The Healthy
and optimistic beacon rows are `Correct.healthyBeacon` and `Correct.optimisticBeacon`. The Sleepy
beacon row is `sleepyBeacon_of` on the Sleepy row inputs, which hold of every run: the Sleepy layer
from the proved anchored frames, provenance and proposal coverage, the service from
`regimeService_of_valid`, and the read inputs from the next-slot carry and the Sleepy deadline
casts (the inputs G4(a) uses). The optimistic and regular FULL rows are `optimisticFull` and
`regularFull`. `honestProposalIncludedConfirmed` composes the rows into G4(b). -/

public section

namespace Consensus.EpbsGoldilocks.Batch

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The Sleepy deadline-cast inputs**, from `deadlineEventsCompatible_sleepy` and the family
suppliers. -/
theorem sleepyDeadlineCast :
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

/-- **The Sleepy read inputs hold of every run.** -/
theorem sleepyReadInputs : SleepyReadInputs ep V :=
  sleepyReadInputs_of_sleepy nextSlotCarry_of_sleepy sleepyDeadlineCast

/-- **The Sleepy row inputs hold of every run.** -/
theorem sleepyRowInputs : SleepyRowInputs ep V :=
  SleepyRowInputs.of_layer1 (sleepyLayer1_of_rest ⟨fun _ h => anchoredFrames_of_sleepy h,
    fun _ clean y i hi => outputProvenance clean y i hi,
    fun _ clean y i p Φ B hy h => sourceProvenance clean y i p Φ B hy h,
    proposalCoverage_of_sleepy sleepyReadInputs⟩) regimeService_of_valid

/-- **Sleepy beacon inclusion** (`Batch.SleepyBeacon`) on every valid excuse-free run. -/
theorem sleepyBeacon : SleepyBeacon (V := V) ep :=
  sleepyBeacon_of sleepyRowInputs sleepyReadInputs

end Consensus.EpbsGoldilocks.Batch

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **G4(b)** (`HonestProposalIncludedConfirmed`) on every valid excuse-free run: the four reads of
an honest proposal from the rows. Conjunct 1 is `Correct.healthyBeacon` on the Healthy branch and
`Batch.sleepyBeacon` on the Sleepy branch; conjunct 2 is `Correct.optimisticBeacon`; conjunct 3 is
`Batch.optimisticFull`; conjunct 4 is `Batch.regularFull`. -/
theorem honestProposalIncludedConfirmed : HonestProposalIncludedConfirmed (V := V) ep := by
  intro r hv hnc i b hP
  dsimp only
  intro hready
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (⟨hB, hD, hprop⟩ | ⟨hS, hprop⟩) v hv'
    · exact Correct.healthyBeacon r hv hnc i b hP hready hB hD hprop v hv'
    · exact Batch.sleepyBeacon r hv hnc i b hP hready hS hprop v hv'
  · intro hB hD hprop v hv' hAJ
    exact Correct.optimisticBeacon r hv hnc i b hP hready hB hD hprop v hv' hAJ
  · intro hPR
    exact Batch.optimisticFull r hv hnc i b hP hready hPR
  · intro hPR hB hD hprop v hv'
    exact Batch.regularFull r hv hnc i b hP hready hPR hB hD hprop v hv'

/-- **G4(c)** (`OracleBoundedPtcImmunity`): G4(a) (`Correct.correct_of_valid`), G4(b)
(`honestProposalIncludedConfirmed`) and payment non-interference (`payment_non_interference`). -/
theorem oracleBoundedPtcImmunity : OracleBoundedPtcImmunity (V := V) ep :=
  ⟨Correct.correct_of_valid, honestProposalIncludedConfirmed, payment_non_interference ep⟩

end Consensus.EpbsGoldilocks

end
