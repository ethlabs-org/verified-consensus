module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Reads
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.PayloadInclusion.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # A run in which a self-built payload is voted for and confirmed

The premises of `payloadVoted_sleepy` hold together on the long run (`LongRun.R1`): it is sleepy,
and validator `0` proposes `B1` with its own bid at slot `1`. Validator `0` also holds the seat of
the slot's payload committee and is ready two delays into the slot, so the theorem gives a YES vote
(`longRun_votes_yes`).

The run ends ten delays after the start of slot `1`, the first time that `payload_confirmed_sleepy`
covers. Its premises hold together there too, `PayloadCommittee` with one seat, so validator `0`
reads FULL of `B1` (`longRun_payload_confirmed`). Validator `1` is honest and asleep, and nobody is
faulty. -/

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

/-- More than half of the payload committee of `B1` is ready and stays honest: it is one seat. -/
theorem longRun_payloadCommittee : PayloadCommittee R1 B1.slot := by
  classical
  obtain ⟨-, -, -, h2, -⟩ := longRun_reads
  have c2 : R1.2.point.lookAhead (2 * R1.1.ΔAC) (4 * R1.1.ΔAC * B1.slot) =
      4 * R1.1.ΔAC * B1.slot + 2 * R1.1.ΔAC := min_eq_left h2.2.1
  have hs : R1.2.sel (.ptc B1.slot) = {⟨0, by decide⟩} := rfl
  unfold PayloadCommittee
  simp only [c2]
  rw [hs, Finset.filter_true_of_mem fun k hk => by
    rw [Finset.mem_singleton.1 hk]; exact ⟨h2.2.2, honest1 _ _⟩]
  simp

/-- **The payload of `B1` is confirmed ten delays after its slot start**, by
`payload_confirmed_sleepy`. -/
theorem longRun_payload_confirmed :
    let u := 4 * R1.1.ΔAC * B1.slot + 10 * R1.1.ΔAC
    ReadyRead ep1 R1 0 u ∧ RunExtends R1 ⟨B1.root, .full⟩ (confirmedRead R1 0 u) := by
  have : ep1.Stock := ⟨fun _ => rfl⟩
  obtain ⟨hP, hready, -, -, -, -, -, h10⟩ := longRun_reads
  exact ⟨h10, payload_confirmed_sleepy longRun_valid.1 longRun_valid.2.1 longRun_regime hP hready
    (honest1 _ _) B1_own longRun_payloadCommittee le_rfl h10⟩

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

/-- info: 'Consensus.EpbsGoldilocks.payload_confirmed_sleepy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.payload_confirmed_sleepy

/-- info: 'Consensus.EpbsGoldilocks.payload_confirmed_handover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.payload_confirmed_handover

/-- info: 'Consensus.EpbsGoldilocks.payload_confirmed_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.payload_confirmed_healthy

/-- info: 'Consensus.EpbsGoldilocks.submitted_confirmed_sleepy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.submitted_confirmed_sleepy

/-- info: 'Consensus.EpbsGoldilocks.submitted_confirmed_handover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.submitted_confirmed_handover

/-- info: 'Consensus.EpbsGoldilocks.submitted_confirmed_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.submitted_confirmed_healthy

/-- info: 'Consensus.EpbsGoldilocks.submitted_finalized_handover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.submitted_finalized_handover

/-- info: 'Consensus.EpbsGoldilocks.submitted_finalized_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.EpbsGoldilocks.submitted_finalized_healthy

end
