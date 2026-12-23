module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SlowVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.FastVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Domain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Timing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Compatibility
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalDelivery
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LockWriter
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Healing.Proposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Confirmed
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.SlowStoredLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LabelTime
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SlowVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # The clean optimistic source and the next proposal, under growing faults

The proposer is honest at its call: its locks and frame are read on the prefix through the call. The
source's writer is honest at its write only. Its counted votes reach the proposer through the
release service owed at each release (`heldAtProposal_of_writer_at`), and the optimistic count is
read across the two cuts (`optimistic_first_proposal_anc_at`). -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- A clean optimistic source, written at a cut of a node honest at it, extends the duty head of
the next honest proposal call, within the finite horizon. -/
theorem clean_optimistic_proposal_parent_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x p : Fin sp.n} {r s i : Nat}
    (hx : x ∈ H (tr.time r)) (hpH : p ∈ H (tr.time i))
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hop : AC.OptimisticLockAt tr.projAC x r s B CV)
    (hs : cleanLabel sp a + sp.k + 2 ≤ s) (hrb : tr.time r ≤ b)
    (hR : drainTime sp a ≤ sp.ts (s + 1 : Nat))
    {ell : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ell.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts (s + 1 : Nat)) (hib : tr.time i ≤ b) :
    Anc (tr.HonestBlocksAt H) B d.head := by
  have hm := hp.run.time_mono
  have ht0 := hp.run.time_nonneg i
  have hΔ := sp.toParams.hΔ
  have hac := Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl
  have hU := hac.localRun.coherent
  have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := AC.ts_succ s
  have hcut := hp.clean_window_timing_at hs s (by have := sp.two_le_k; clear * - this; omega)
  have hsg : AC.gbar g + 4 * sp.Δ ≤ sp.ts s := by
    have hz := ProtocolBlocks.lt_cutZ sp g
    linarith only [hcut, hz, hΔ]
  have hrs : ∀ k ≤ i, tr.projAC.RestartAt p k → tr.time k < sp.ts s := by
    intro k hki hk
    apply (hp.restart_le_before_at (hp.run.antitone (hm hki) hpH)
      (Compose.projAC_restartAt.mp hk) ((hm hki).trans hib)).trans_lt
    rw [ProtocolBlocks.cutZ_eq] at hcut
    have := (AC.ts_le_iff sp).mp hcut
    exact (AC.ts_lt_iff sp).mpr (by clear * - this; omega)
  obtain ⟨hPhi, hPhiU⟩ := Compose.Growing.frameIn_at hp.run hp.noColl hpH hci
  rcases hp.clean_source_proposal_domain_before_at hx hpH (Or.inl ⟨CV, Or.inr hop⟩) hs
      (by clear * -; omega) hrb hR hci hcall hd hti hib with hBF | hV
  · obtain ⟨hstart, hhead⟩ := Compose.acProposal_start_anc_head hPhi hd
    exact hBF.trans (Anc.mono hPhiU ((hPhi.rooted.2 _ hstart).trans hhead))
  have hFB := (hPhi.rooted.2 B hV.1).mono hPhiU
  -- the proposer's locks of a label `≥ s` are of label `s`, so compatible with `B`
  have hhigh : AC.HighLocksCompatible (tr.HonestBlocksAt H) (tr.projAC.state p i)
      (tr.time i) s B := by
    refine AC.highLocksCompatible_iff.2 fun l hl _ hls X hX hXr => ?_
    obtain ⟨L, hL, hLr, D, hLD, q, hqi, DV, hpq, hD⟩ :=
      AC.Growing.stored_lock_below_origin_at hac hpH hl
    obtain rfl : L = X := hU.1 hL hX (hLr.trans hXr.symm)
    have hlt : l.slot < s + 1 := by
      refine Outcome.label_lt_of_le_ts (hp.run.time_nonneg q)
        (hD.imp (fun ⟨_, hu, _⟩ => hu.2.2.1) fun ⟨_, _, _, hsl, _⟩ => hsl) (hti ▸ hm hqi.le) ?_
      intro _ he htq
      rcases hD with ⟨_, ⟨_, _, ht, _⟩, _⟩ | hop'
      · change tr.time q = sp.ts l.slot + 6 * sp.Δ at ht
        rw [he] at ht
        linarith
      · exact Compose.proposal_no_optimistic_of (hp.run.upTo ht0) (hp.noColl.upTo _)
          (by rw [RunTrace.upTo_projAC]
              exact AC.CommitteePAt.upTo hm hp.run.antitone hp.committeeFacts.hP _)
          (hp.committee_cs2_at (s := s + 1) (by linarith) (hti ▸ hib) ht0 hib) hpH
          (by rw [RunTrace.upTo_projAC]; exact (Trace.upTo_callAt _).mpr ⟨le_rfl, hci⟩) hcall hti
          p hpH q hqi D DV (by
            rw [RunTrace.upTo_projAC]
            exact he ▸ (AC.upTo_optimisticLockAt hm).mpr ⟨hm hqi.le, hop'⟩)
    rw [show l.slot = s by omega] at hD
    exact Compose.Growing.compatible_of_anc_left hU hLD
      (hp.sources_same_label_compatible_at hpq hx hD (Or.inr hop) ((hm hqi.le).trans hib) hrb hcut)
  refine AC.Growing.ProposalSources.optimistic_first_proposal_anc_at hac hp.committeeFacts.hP
    (hp.committeeFacts.hsize s) (hp.committee_cs2_at (by linarith only [hsg, hΔ])
      (by linarith only [hti, hts, hib, hΔ]) ht0 hib) hx hop .refl hpH hci
    (AC.proposal_slot hti) hd ⟨hV.1, Or.inl hV⟩ ?_ hhigh
  intro v hv
  obtain ⟨hvs, hsend, D, hD, hDr, hBD, hacc⟩ := fastLock_writer_at hac.localRun hac.vstart hx
    (Or.inr hop) v hv
  have hFD := hFB.trans hBD
  refine AC.Growing.heldAtProposal_of_writer_at hac.localRun hac.vstart
    (hp.sync.ac_service_at hp.run (AC.le_gbar g))
    (by linarith) (b := b) (by rw [hti, hts] at hib; linarith) hpH hci hti hrs hvs hsend
    ⟨D, hD, hDr, hFD, ?_⟩
  rcases hacc with hg | ⟨q, hqH, hq, hqt⟩
  · exact Or.inl hg
  by_cases hg : AC.gbar g ≤ tr.time q
  · exact Or.inr (Or.inl ⟨q, hqH, hq, hg, hqt⟩)
  -- an acceptance before the reset is relayed to the proposer by the catch-up
  obtain ⟨k, hki, hak, hkt⟩ := Consensus.Goldilocks.Growing.LocalRun.acCatchAt
    hp.run.toLocalRun hp.catchUp hqH hq (not_le.mp hg)
    hpH hci (by rw [hti, hts]; linarith) hFD
  exact Or.inr (Or.inr ⟨k, hki, hak, by change tr.time k < _; linarith⟩)

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
