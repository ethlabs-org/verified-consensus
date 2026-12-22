module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Batch.SleepyBeacon
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Batch.OptimisticFull
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Batch.RegularFull
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.PaymentNonInterference.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main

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

/-- **Sleepy beacon inclusion** (`Batch.SleepyBeacon`) on every valid excuse-free run. -/
theorem sleepyBeacon [ep.Stock] : SleepyBeacon (V := V) ep :=
  sleepyBeacon_of Correct.sleepyRowInputs Correct.sleepyReadInputs

end Consensus.EpbsGoldilocks.Batch

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **G4(b)** (`HonestProposalIncludedConfirmed`) on every valid excuse-free run: the four reads of
an honest proposal. The regular beacon read follows from `Correct.healthyBeacon` or
`Batch.sleepyBeacon`. The other rows are `Correct.optimisticBeacon`, `Batch.optimisticFull`
and `Batch.regularFull`. -/
theorem honestProposalIncludedConfirmed [ep.Stock] : HonestProposalIncludedConfirmed
    (V := V) ep := by
  intro r hv hnc i b hP
  dsimp only
  intro hready
  refine ⟨Correct.healthyBeacon r hv hnc i b hP hready,
    Batch.sleepyBeacon r hv hnc i b hP hready, ?_, ?_, ?_⟩
  · intro hB hD hprop v hv' hAJ
    exact Correct.optimisticBeacon r hv hnc i b hP hready hB hD hprop v hv' hAJ
  · intro hPR
    exact Batch.optimisticFull r hv hnc i b hP hready hPR
  · intro hPR hB hD hprop v hv'
    exact Batch.regularFull r hv hnc i b hP hready hPR hB hD hprop v hv'

/-- **G4(c)** (`OracleBoundedPtcImmunity`): G4(a) (`Correct.correct_of_valid`), G4(b)
(`honestProposalIncludedConfirmed`) and payment non-interference (`payment_non_interference`). -/
theorem oracleBoundedPtcImmunity [ep.Stock] : OracleBoundedPtcImmunity (V := V) ep :=
  ⟨Correct.correct_of_valid, honestProposalIncludedConfirmed, payment_non_interference ep⟩

end Consensus.EpbsGoldilocks

end
