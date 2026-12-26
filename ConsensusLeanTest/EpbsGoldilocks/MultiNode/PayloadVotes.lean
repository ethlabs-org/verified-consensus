module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Reads
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.PayloadInclusion.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # A run in which a self-built payload is voted for

The premises of `payloadVoted_sleepy` hold together on the long run (`LongRun.R1`): it is sleepy,
and validator `0` proposes `B1` with its own bid at slot `1`. Validator `0` also holds the seat of
the slot's payload committee and is ready two delays into the slot, so the theorem gives a YES vote
(`longRun_votes_yes`).

Validator `1` is honest and asleep, and nobody is faulty. -/

namespace Consensus.EpbsGoldilocks.MultiNode.Reads

open LongRun Goldilocks Kit Model

/-- `B1` carries its proposer's own bid. -/
theorem B1_own : B1.acPayload.bid.builder = B1.proposer := by
  change it1.header.bid.builder = k0
  rw [itemOK_it1.bid]

theorem longRun_regime : Sleepy (epbsLeaders ep1) (epbsAdvert ep1) run1 :=
  (sleepy_iff (F := epbsFamily ep1) (K := epbsAdvert ep1) Correct.epbsLeaders_observes run1).1
    longRun_sleepy

/-- **A payload committee member votes YES for the payload of `B1`**, by `payloadVoted_sleepy`. -/
theorem longRun_votes_yes : PayloadVoted R1 B1 ∧
    ∃ k ∈ R1.2.sel (.ptc B1.slot),
      ReadyRead ep1 R1 (R1.2.key k) (4 * R1.1.ΔAC * B1.slot + 2 * R1.1.ΔAC) ∧
      ∃ i, SendOrAdmitAt R1 (R1.2.key k) i (.ptc (yesBallot B1 k)) := by
  have : ep1.Stock := ⟨fun _ => rfl⟩
  obtain ⟨hP, hready, -⟩ := longRun_reads
  have ht : (4 * R1.1.ΔAC * B1.slot : Time) = 4 := by rw [B1_slot]; rfl
  have hvote : PayloadVoted R1 B1 := payloadVoted_sleepy longRun_valid.1 longRun_valid.2.1
    longRun_regime hP hready (honest1 _ _) B1_own
  have hseat : k0 ∈ R1.2.sel (.ptc B1.slot) := by decide
  have hread : ReadyRead ep1 R1 (R1.2.key k0) (4 * R1.1.ΔAC * B1.slot + 2 * R1.1.ΔAC) := by
    rw [ht]
    exact readyRead0 _ (by decide) (by decide)
  obtain ⟨i, hi, -⟩ := hvote.sent k0 hseat hread
  exact ⟨hvote, k0, hseat, hread, i, hi⟩

end Consensus.EpbsGoldilocks.MultiNode.Reads

set_option linter.style.longLine false

/-- info: 'Consensus.EpbsGoldilocks.payloadVoted_sleepy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.payloadVoted_sleepy

/-- info: 'Consensus.EpbsGoldilocks.payloadVoted_handover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.payloadVoted_handover

/-- info: 'Consensus.EpbsGoldilocks.payloadVoted_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.payloadVoted_healthy

end
