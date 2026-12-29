module
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsShownObligations
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Steady
import ConsensusLeanLayers.Slots.EpbsCorrect
import ConsensusLeanLayers.Slots.EpbsFollows
import ConsensusLeanLayers.Slots.EpbsReads
import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsShows
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # What the example runs of ePBS need, in a sleepy run

The library has the runs on which the certified situations occur. It leaves open what the protocol
does on them: that nodes follow the block of an honest proposer (`sleepyFollowed`), and that
transactions get in as long as few are away (`steadyLive`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **In a sleepy run the nodes follow the block of an honest proposer** that is always awake. -/
theorem sleepyFollowed (hc : Faithful r) (hF : NoneAlone r) (h : Sleepy (epbsAdvert ep) r.2) {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (haw : ∀ t, r.1.awake (r.2.key B.proposer) t = true)
    (hz : 4 * r.1.ΔAC * (B.slot : Time) + 5 * r.1.ΔAC ≤ r.2.horizon) : Followed r r.2.horizon B := by
  obtain ⟨hn, _, few, fine⟩ := sleepy_good hc h
  have hΔ := r.1.ΔAC_pos
  have ha : lookAhead r = 5 * r.1.ΔAC := rfl
  have hW : 4 * r.1.ΔAC ≤ lookAhead r := by linarith
  have ho := honest_nonempty hn
  obtain ⟨n, hBs⟩ : ∃ n, B.slot = n + 1 := Nat.exists_eq_succ_of_ne_zero (proposed_slot_pos hB.1).ne'
  have hz : time r (4 * (n + 1) + 5) ≤ r.2.horizon := by
    refine le_trans (le_of_eq ?_) hz
    rw [hBs]
    unfold time
    push_cast
    ring
  exact followed hc hW ha.le (payloads_get_in hc ho hF hW (.inl le_rfl) few) (fun s _ hs => ⟨fun i _ hi => (fine i ((time_mono (by omega)).trans hs)).1, Nat.zero_le _, .inl rfl⟩) (Nat.zero_le n) (prompt_of_psync h.1) (time_nonneg _)
    (fine n ((time_mono (by omega)).trans hz)).2 hB hBs haw hz (.inr rfl)

/-- **Transactions get in in a sleepy run in which few are away**: every slot is good then. -/
theorem steadyLive (hc : Faithful r) (hF : NoneAlone r) (h5 : 5 ≤ Fintype.card V) (steady : Outages.Steady (committeeSeats ep) r.2) (h : Sleepy (epbsAdvert ep) r.2)
    (led : ∀ cap i, LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap i 0 r.2.horizon) : (reads r.2).TxLive (catchUp r) .confirmed 0 (delays r.2 (4 * ((1 : ℕ+) : Nat) + 12)) :=
  sleepyLive hc hF h (EpbsGoldilocks.Correct.goodSlots_of_steady h5 ⟨hc.exec, hc.digests⟩ steady h.1 led fun _ _ hB haw hz => sleepyFollowed hc hF h hB haw hz) (by linarith [r.1.ΔAC_pos])

end Consensus.Layers.Slots.EpbsRun
end
