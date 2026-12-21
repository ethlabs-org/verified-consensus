module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Unlocked
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SnapshotHeight
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Reset sources and the original snapshot frontier

The reset signer is honest at its signing (`IsReset`) and signs above `H_z`, which bounds
the reset below by the snapshot alone: no fault count, service or awake premise.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- **The reset lies after the snapshot**: its row is above `H_z` (`cutZ_lt_of_signAt`). The growing
form of `cutZ_lt_reset_of_snapshot`; no fault count. -/
theorem cutZ_lt_reset_of_snapshot_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hsnapshot : ∃ j, FirstCutAfter tr j (cutZ sp.toParams g))
    (hR : IsReset tr H g a) : cutZ sp.toParams g < a := by
  obtain ⟨⟨y, k, att, hyz, hs, hh, rfl⟩, -⟩ := hR
  obtain ⟨j, hj⟩ := hsnapshot
  exact cutZ_lt_of_signAt hrun.toLocalRun hj (hrun.antitone (le_max_right _ _) hyz) hs hh.ge

/-- Finite reset premises suffice; the snapshot is observed before their horizon. -/
theorem ResetPremisesUpTo.cutZ_lt_reset_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) : cutZ sp.toParams g < a :=
  let ⟨j, hj, _⟩ := hp.snapshot
  cutZ_lt_reset_of_snapshot_at hp.run ⟨j, hj⟩ hp.reset

/-- A slot from the reset's clean label on starts after `ḡ`: the reset is after `c_z`, and the
clean label's slot after the reset's. -/
theorem ResetPremisesUpTo.gbar_le_ts_of_clean_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) {s : Nat}
    (hs : cleanLabel sp a ≤ s) : AC.gbar g ≤ sp.ts s := by
  have hca := hp.cutZ_lt_reset_at
  have hlc := ProtocolBlocks.lt_cutZ sp g
  have hΔ := sp.toParams.hΔ
  have ha0 : 0 ≤ a := by linarith [AC.gbar_nonneg g]
  rw [cleanLabel_eq] at hs
  by_contra h
  have hsa := (AC.ts_le_iff_le_slot sp ha0 s).mp (le_trans (not_le.mp h).le (by linarith))
  omega

end Consensus.Goldilocks.Healing.Growing

end
