module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.ResultDomain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Timing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Compatibility
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.SlowStoredLocks
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A clean slow source and the later votes, under growing faults

The writer is honest at its own write; its frame, pool and locks are read on the prefix through the
write.

* `ResetPremisesUpTo.slow_source_votes_before_at`: a clean slow source is extended by every later
  vote through the horizon (the latest-result induction on its result); a later voter's live
  stored locks of labels up to the source's are compatible with it. -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- **A clean slow source is extended by every later vote** of a node honest at it, through the
horizon: the latest-result induction on the source's result. -/
theorem slow_source_votes_before_at {cm : Time → Finset (Fin sp.n)}
    {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {r s : Nat} (hx : x ∈ H (tr.time r))
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hslow : AC.SlowLockAt tr.projAC x r s B)
    (hs : cleanLabel sp a + sp.k + 2 ≤ s) (hrb : tr.time r ≤ b) :
    ∀ i, tr.time i ≤ b → ∀ y, y ∈ H (tr.time i) → ∀ ell e, AC.CastAt tr.projAC y i ell e →
      s < e.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  rcases hp.quarantine_or_cover_at le_rfl with hpre | hc
  swap
  · -- under the high-source cover: S2, the slow lock past the drain being a member
    intro i hib y hy ell e hcast hsi
    exact Compose.Growing.healed_source_votes_at hc.s2
      (Compose.Growing.HealedOrigin.of_lock (rL := healedLockFloor sp a)
        (rO := healedOriginFloor sp a) hs
        (Compose.Growing.lockWithin_iff.2 ⟨x, r, hx, hrb, Or.inr hslow⟩)) .refl
      (Compose.Growing.hVoteAt_iff.2 ⟨hy, ell, hcast⟩) hib hsi
  obtain ⟨ellX, C, hupd, hconf, hdeep⟩ := id hslow
  have hBC := ((AC.deepest_mem hdeep).1.1.2.2).mono
    (Compose.Growing.frameIn_at hp.run hp.noColl hx hupd.1).2
  have hres : AC.ResultAt tr.projAC x r s C
      (AC.fastCounted sp (tr.projAC.state x r) ellX.frame s C) :=
    ⟨ellX, hupd, hconf, rfl⟩
  apply hp.late_result_prefix_votes_before_at hx hres hBC hrb
    (hp.clean_window_timing_at hs s (by have := sp.two_le_k; clear * - this; omega))
  · intro y i ell e hy hcast hib hsi hprior
    exact ProposalImpl.result_prefix_vote_domain_before_of_quarantine_at hp hx hy hres hBC hs hrb
      hcast hsi hib (fun z q hz hqi e' hv hse => hprior z q e' hqi
        (Compose.Growing.hVoteAt_iff.mpr ⟨hz, hv⟩) hse) hpre
  · intro y i ell e hy hcast hib hfirst
    have hsl : e.msg.slot = sp.slot (tr.time i) :=
      (Compose.Growing.castAt_spec_at hp.run hp.noColl hy hcast).2.1
    -- each older live stored lock compares with the slow source at its own label
    exact AC.Growing.slow_stored_locks_of_same_label
      (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl) hx hy hslow hrb hib
      (hfirst.symm.trans hsl).le fun n hn hns q R RV hxq hqb hR k O CV hyk hkb hO =>
        hp.sources_same_label_compatible_at hxq hyk (.inl hR) hO hqb hkb
          (hp.clean_window_timing_at hs n (by omega))

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
