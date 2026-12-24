module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.OldSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.FoundationSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Compatibility
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.FastVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut

public section

/-! # Protected sources compared with high origins

A lock written at a clean label is compatible with every high origin written within the horizon.
-/

namespace Consensus.Goldilocks.Healing.Growing.ProposalImpl

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- A clean protected source compares with every bounded high origin at its own honest cut: by the
votes for that origin at the source's label if it is older, by the votes for the source if it is
later, and by the sources' own compatibility at the same label. -/
theorem protected_source_compatible_high_origin_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {r s : Nat} (hx : x ∈ H (tr.time r))
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hsource : (∃ CV, AC.FastLockAt tr.projAC x r s B CV) ∨ AC.SlowLockAt tr.projAC x r s B)
    (hs : cleanLabel sp a + sp.k + 2 ≤ s) (hrb : tr.time r ≤ b)
    {y : Fin sp.n} {q t : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g y q t D) (hqb : tr.time q ≤ b) :
    Compatible (tr.HonestBlocksAt H) B D := by
  have hts := hp.clean_window_timing_at hs s (by have := sp.two_le_k; omega)
  obtain ⟨C, CV, hC, hBC⟩ := Compose.Growing.lock_below_origin_at hp.run hp.noColl hx hsource
  rcases lt_trichotomy t s with h | rfl | h
  · obtain ⟨z, j, hz, hj, e, hv, hes, W, hW, hWr, hCW⟩ : ∃ z j, z ∈ H (tr.time r) ∧ j ≤ r ∧
        ∃ e, AC.VoteAt tr.projAC z j e ∧ e.msg.slot = s ∧
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
      rcases hC with hC | hC
      · obtain ⟨z, hz, j, hj, e, hv, _, hes, hCH⟩ := result_supporter_at hp hx hC .refl hrb hts
        exact ⟨z, j, hz, hj.le, e, hv, hes, hCH⟩
      · exact (hp.optimistic_supporter_at hx hrb (ProtocolBlocks.gbar_le_of_cutZ_le sp hts) hC).2
    have hjr := hp.run.time_mono hj
    exact hp.target_compatible_older_origin_at ho hqb (hp.run.antitone hjr hz) hv
      (hjr.trans hrb) hes h ⟨W, hW, hWr, hBC.trans hCW⟩
  · have hy := hp.run.antitone (le_max_right _ _) ho.1
    obtain ⟨_, E, _, _, hfl, hDE⟩ := highOrigin_raw_head_at hp.run hp.noColl ho
    obtain ⟨O, _, hO, hEO⟩ :=
      Compose.Growing.lock_below_origin_at hp.run hp.noColl hy (Or.inl ⟨_, hfl⟩)
    exact Compose.Growing.compatible_of_anc_both
      (Compose.Growing.honest_blocks_coherent hp.run hp.noColl) hBC (hDE.trans hEO)
      (hp.sources_same_label_compatible_at hx hy hC hO hrb hqb hts)
  · refine hp.target_compatible_later_origin_before_at ho (Nat.lt_succ_self q) hqb h
      fun z i e hi hv hsi => ?_
    obtain ⟨hz, ell, hcast⟩ := Compose.Growing.hVoteAt_iff.1 hv
    have hib := (hp.run.time_mono (Nat.lt_succ_iff.1 hi)).trans hqb
    rcases hsource with ⟨CV, hfast⟩ | hslow
    · exact hp.fast_source_votes_before_at hx hfast hs hrb i hib z hz ell e hcast hsi
    · exact hp.slow_source_votes_before_at hx hslow hs hrb i hib z hz ell e hcast hsi

end Consensus.Goldilocks.Healing.Growing.ProposalImpl

end
