module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SlowVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Service
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.RawWriterTree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Seed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.VoterReceipt
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # The vote domain of a clean optimistic source, under growing faults

A clean optimistic
source, written by a node honest at its write, is below the frame root of a later vote of a node
honest at it, or viable in its voter block tree, given the earlier votes of nodes honest at them.
The held-target vote domain (`held_target_vote_domain_before_of_quarantine_at`) receives the
source held by its writer, its availability to the voter
(`raw_writer_voterBlockTree_before_at`), the reset seed, and the comparisons with every high origin
written before the vote: an older one through an honest supporter of the source, one of the
source's label through the same-label comparisons, a later one through the earlier votes. -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- **A clean optimistic source has the vote domain** of every later vote of a node honest at it
through the horizon, given the earlier votes of nodes honest at them, inside the deep quarantine
(`hpre`). -/
theorem optimistic_vote_domain_before_of_quarantine_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {r s i : Nat}
    (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time i))
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hop : AC.OptimisticLockAt tr.projAC x r s B CV)
    (hs : cleanLabel sp a + sp.k + 2 ≤ s) (hrb : tr.time r ≤ b)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcast : AC.CastAt tr.projAC y i ell e) (hsi : s < e.msg.slot) (hib : tr.time i ≤ b)
    (hprior : ∀ z q, z ∈ H (tr.time q) → q < i → ∀ e', AC.VoteAt tr.projAC z q e' →
      s < e'.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hpre : InQuarantine sp g b) :
    Anc (tr.HonestBlocksAt H) B ell.frame.F ∨
      B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot) := by
  have hm := hp.run.time_mono
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  obtain ⟨hBx, z, q, hz, hqr, ev, hv, hvs, hVB⟩ := hp.optimistic_supporter_at hx hrb
    (hp.gbar_le_ts_of_clean_at (by omega)) hop
  have hzq : z ∈ H (tr.time q) := hp.run.antitone (hm hqr) hz
  have hqb := (hm hqr).trans hrb
  obtain ⟨v, d, m, S, hseed, hda, hma⟩ := hp.reset_seed_at
  have hdb := hda.trans hp.reset_le
  have hms : m < s := by rw [cleanLabel_eq] at hs; omega
  have hts := hp.clean_window_timing_at hs s (by have := sp.two_le_k; clear * - this; omega)
  apply hp.held_target_vote_domain_before_of_quarantine_at hx hy hBx hrb hcast hib
    (ProposalImpl.raw_writer_voterBlockTree_before_at hp hx hy (Or.inr (Or.inr hop)) .refl
      (by linarith [ProtocolBlocks.lt_cutZ sp g, sp.toParams.hΔ]) hcast hsi) hseed hdb
    (by omega) (hp.target_compatible_older_origin_at hseed hdb hzq hv hqb hvs hms hVB) ?_ ?_ ?_
    hpre
  · intro w c n O hci ho
    have hcb := (hm hci.le).trans hib
    rcases lt_trichotomy n s with hn | rfl | hn
    · exact hp.target_compatible_older_origin_at ho hcb hzq hv hqb hvs hn hVB
    · have hw := hp.run.antitone (le_max_right _ _) ho.1
      obtain ⟨_, D, _, _, hfl, hOD⟩ := ProposalImpl.highOrigin_raw_head_at hp.run hp.noColl ho
      obtain ⟨R, _, hR, hDR⟩ :=
        Compose.Growing.lock_below_origin_at hp.run hp.noColl hw (Or.inl ⟨_, hfl⟩)
      exact Compose.Growing.compatible_of_anc_both hU .refl (hOD.trans hDR)
        (hp.sources_same_label_compatible_at hx hw (Or.inr hop) hR hrb hcb hts)
    · exact hp.target_compatible_later_origin_before_at ho hci hcb hn
        fun z' q' e' hq'i hv' hse => hprior z' q' (Compose.Growing.hVoteAt_iff.mp hv').1 hq'i e'
          (Compose.Growing.hVoteAt_iff.mp hv').2 hse
  · intro w c n O hci ho
    exact hp.origins_compatible_at hseed hdb ho ((hm hci.le).trans hib)
  · intro w c n O hci ho w' c' n' O' hci' ho'
    exact hp.origins_compatible_at ho ((hm hci.le).trans hib) ho' ((hm hci'.le).trans hib)

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
