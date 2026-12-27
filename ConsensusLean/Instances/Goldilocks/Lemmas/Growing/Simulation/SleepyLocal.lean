module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Supply.Fields
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksHealing
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A local supplier for every setup

A local supplier has a healing part, and `goldilocks_ac_healing` gives it only for a timeout that is
long enough and a calendar with a signing gap. The sleepy and outage claims do not use the healing
part. At a release hold of `4δ_t` delays its premises cannot hold (`premises_false`), so it is
there for every setup, and says nothing. -/

namespace Consensus.Goldilocks.Generic

open AC (ACParams Payload)

variable {sp : ACParams} {sign : Fin sp.n → Time → Bool}

/-- The attestation delay covers the release hold and ends within the timeout, so no premises have a
release hold as long as the timeout. -/
private theorem premises_false {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {sg : (goldilocksNode sp).Msg → Fin sp.n}
    {g ΔF b : Time}
    (h : Premises tr H cm βK proposer dg sg g ΔF b (((4 * sp.toParams.δt : Nat) : Time) * sp.Δ)) :
    False := by
  have h1 := h.sync.hold_le
  have h2 := h.timeoutDelay 0
  have h3 : 0 < sp.toParams.Δ := sp.toParams.hΔ
  rw [sp.slotTime_eq, sp.slotTime_eq] at h2
  change ((4 * sp.toParams.δt : Nat) : Time) * sp.toParams.Δ ≤ ΔF at h1
  push_cast at h1 h2
  simp only [zero_add, mul_zero] at h2
  linarith [mul_right_comm (4 : Time) sp.toParams.Δ (sp.toParams.δt : Time)]

/-- **Every setup has a local supplier** at its data equations, whatever its timeout and signing
calendar. -/
theorem goldilocksACCorrectLocal_every :
    goldilocksACCorrectLocal sp sign 0 (4 * sp.toParams.δt) :=
  goldilocksACCorrectLocal_of_healing
    ⟨goldilocksRunInterface sp sign,
      { warmup := 2 * sp.k
        follow := 3 + (0 + 3) / 4
        reportDelay := 0
        drain := 2 * sp.k + 5
        ResetAdmissible := ResetInBudget sp.toParams sp.deepDepth (2 * sp.k + 5)
        follow_le := fun _ h => (premises_false h).elim
        report_in_frame := goldilocks_report_in_frame
        proposal_height := goldilocks_proposal_height
        report_follow := fun _ _ h => (premises_false h).elim
        heal_after_reset := fun _ _ h => (premises_false h).elim },
      goldilocksRunInterface_data, rfl, rfl, rfl, rfl, rfl⟩

end Consensus.Goldilocks.Generic

end
