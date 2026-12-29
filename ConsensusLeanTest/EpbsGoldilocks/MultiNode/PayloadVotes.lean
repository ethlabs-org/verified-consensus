module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Reads
public import ConsensusLeanLayers.Slots.EpbsHonestSlot
import ConsensusLeanLayers.Slots.EpbsHonestSlotProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # A run in which a self-built payload is voted for

The premises of `honestSlots` hold together on the long run (`LongRun.R1`): it is sleepy, and
validator `0` proposes `B1` with its own bid at slot `1`. Validator `0` also holds the seat of the
slot's payload committee and is ready two delays into the slot, so the theorem gives a YES vote
(`longRun_votes_yes`).

Validator `1` is honest and asleep, and nobody is faulty. -/

namespace Consensus.EpbsGoldilocks.MultiNode.Reads

open LongRun Goldilocks Kit Model Layers.Slots.EpbsRun

/-- `B1` carries its proposer's own bid. -/
theorem B1_own : B1.acPayload.bid.builder = B1.proposer := by
  change it1.header.bid.builder = k0
  rw [itemOK_it1.bid]

theorem longRun_regime : Sleepy (epbsAdvert ep1) run1 :=
  (sleepy_iff (F := epbsFamily ep1) (K := epbsAdvert ep1) run1).1 longRun_sleepy

/-- **A payload committee member votes YES for the payload of `B1`**, by `honestSlots`. -/
theorem longRun_votes_yes : CommitteesVote R1 B1 ∧
    ∃ k ∈ R1.2.sel (.ptc B1.slot),
      ReadyRead ep1 R1 (R1.2.key k) (4 * R1.1.ΔAC * B1.slot + 2 * R1.1.ΔAC) ∧
      ∃ i, SendOrAdmitAt R1 (R1.2.key k) i
        (.ptc ⟨k, B1.slot, ⟨B1.root, B1.acPayload.bid.digest, true⟩⟩) := by
  obtain ⟨hP, hready, -⟩ := longRun_reads
  have ht : (4 * R1.1.ΔAC * B1.slot : Time) = 4 := by rw [B1_slot]; rfl
  have hvote : CommitteesVote R1 B1 := honestSlots ep1 _ (fun _ => rfl) R1 longRun_valid.1
    longRun_valid.2.1 _ _ hP hready (honest1 _ _) (.inl longRun_regime)
  have hseat : k0 ∈ R1.2.sel (.ptc B1.slot) := by decide
  have hread : ReadyRead ep1 R1 (R1.2.key k0) (4 * R1.1.ΔAC * B1.slot + 2 * R1.1.ΔAC) := by
    rw [ht]
    exact readyRead0 _ (by decide) (by decide)
  obtain ⟨i, hi, -⟩ := hvote.payload (hvote.own B1_own) k0 hseat hread
  exact ⟨hvote, k0, hseat, hread, i, hi⟩

end Consensus.EpbsGoldilocks.MultiNode.Reads
end
