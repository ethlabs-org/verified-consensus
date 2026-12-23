module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Sources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionMembers

public section

/-! # A clean raw source compared with a bounded high origin -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- A clean raw source compares with each high origin written through the horizon. -/
theorem clean_source_compatible_high_origin_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {r s : Nat} (hx : x ∈ H (tr.time r))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hC : AC.ResultAt tr.projAC x r s C CV ∨ AC.OptimisticLockAt tr.projAC x r s C CV)
    (hs : cleanLabel sp a + 2 * sp.k + 1 ≤ s) (hrb : tr.time r ≤ b)
    {y : Fin sp.n} {q t : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g y q t D) (hqb : tr.time q ≤ b) :
    Compatible (tr.HonestBlocksAt H) C D := by
  have hclean : cleanLabel sp a + sp.k + 2 ≤ s := by have := sp.two_le_k; omega
  have hts := hp.clean_window_timing_at hclean s (by have := sp.two_le_k; omega)
  rcases lt_trichotomy t s with h | rfl | h
  · obtain ⟨z, j, e, hz, hv, hjb, hes, hCH⟩ := healed_member_supporter_at hp hts (.of_origin
      (by simp only [healedOriginFloor, healedLockFloor]; omega)
      (Compose.Growing.originWithin_iff.2 ⟨x, r, CV, hx, hrb, hC⟩))
    exact hp.target_compatible_older_origin_at ho hqb hz hv hjb hes h hCH
  · have hy := hp.run.antitone (le_max_right _ _) ho.1
    obtain ⟨_, E, _, _, hfl, hDE⟩ :=
      ProposalImpl.highOrigin_raw_head_at hp.run hp.noColl ho
    obtain ⟨O, _, hO, hEO⟩ :=
      Compose.Growing.lock_below_origin_at hp.run hp.noColl hy (Or.inl ⟨_, hfl⟩)
    exact Compose.Growing.compatible_of_anc_both
      (Compose.Growing.honest_blocks_coherent hp.run hp.noColl) .refl (hDE.trans hEO)
      (hp.sources_same_label_compatible_at hx hy hC hO hrb hqb hts)
  · refine hp.target_compatible_later_origin_before_at ho (Nat.lt_succ_self q) hqb h
      fun z i e hi hv hsi => ?_
    obtain ⟨hz, ell, hcast⟩ := Compose.Growing.hVoteAt_iff.1 hv
    have hib := (hp.run.time_mono (Nat.lt_succ_iff.1 hi)).trans hqb
    rcases hC with hC | hC
    · exact hp.clean_result_prefix_votes_before_at hx hC .refl hs hrb i hib z hz ell e hcast hsi
    · exact hp.fast_source_votes_before_at hx (Or.inr hC) hclean hrb i hib z hz ell e hcast hsi

/-- **A clean raw source compares with every healed member, under the cover.** A clean source of
label at least the origin floor is itself a member of the healed family (an origin), so S1 makes it
compatible with every member written through the horizon, and a block below it is too. -/
theorem clean_source_compatible_healed_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {r s : Nat} (hx : x ∈ H (tr.time r))
    {C R : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hC : AC.ResultAt tr.projAC x r s C CV ∨ AC.OptimisticLockAt tr.projAC x r s C CV)
    (hs : cleanLabel sp a + 2 * sp.k + 1 ≤ s) (hrb : tr.time r ≤ b)
    (hRC : Anc (tr.HonestBlocksAt H) R C) (hc : HighSourceCover tr H g a b)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {j : Nat}
    (hD : Compose.Growing.HealedOrigin tr H g (healedLockFloor sp a) (healedOriginFloor sp a) D j
      b) : Compatible (tr.HonestBlocksAt H) R D := by
  have hCmem : Compose.Growing.HealedOrigin tr H g (healedLockFloor sp a) (healedOriginFloor sp a)
      C s b :=
    Compose.Growing.HealedOrigin.of_origin
      (by simp only [healedOriginFloor, healedLockFloor]; omega)
      (Compose.Growing.originWithin_iff.2 ⟨x, r, CV, hx, hrb, hC⟩)
  exact Compose.Growing.compatible_of_anc_left
    (Compose.Growing.honestBlocksAt_coherent hp.run hp.noColl) hRC (hc.s1 C s D j hCmem hD)

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
