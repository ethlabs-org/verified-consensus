module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry

/-! # The sleepy six-delay beacon read, with the proposer honest through its hold

This is the `Batch.SleepyBeacon` claim for a proposer that is still honest one delay
after its slot start. Without that hold the claim is not addressed here. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Sleepy beacon inclusion at six delays, under hold.** -/
theorem beaconAtSix_of_hold (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V)
    {r : (epbsSystem ep V).Run} (hrun : RunSleepy r)
    {i : Nat} {b : Beacon (Fintype.card V)} (hb : Proposed ep r i b)
    (hready : ReadyRead ep r (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot))
    (hhold : r.2.point.HonestAt (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot + r.1.ΔAC)) :
    Batch.BeaconAtSix ep r b := by
  have hte := proposed_time hb
  intro v hvr
  have hinc := heldProposalCoverage hr hrun.fromGenesis
    (h.service r hrun.clean.1 hrun.clean.2 hrun.sleepy) hb (proposed_slot_pos hb)
    (by rw [hte]; exact hready) (by rw [hte]; exact hhold)
    (by rw [hte]) hvr
  exact onChain_of_runExtends hrun.clean hb hvr hinc

end Consensus.EpbsGoldilocks

end
