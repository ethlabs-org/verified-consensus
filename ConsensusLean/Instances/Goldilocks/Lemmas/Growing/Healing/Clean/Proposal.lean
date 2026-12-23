module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SlowVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.FastVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Domain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Ancestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Confirmed
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Unlock
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResetSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.FoundationSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.PivotWalk
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # The clean-source proposal parent, under growing faults

The proposal of a node honest at its call extends every clean raw source, written by a node honest
at its write, at least two labels earlier.

This is the generic proposal walk (`Compose.Growing.proposal_walk_passes_from`) at the source: it
is below the proposer's root or viable (`clean_source_proposal_domain_before_at`), every honest
vote of the preceding slot extends it (`fast_source_votes_before_at`,
`slow_source_votes_before_at`), and it is compatible with the lock writes of the live stored locks,
whose labels are clean after the drain. -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- **An honest proposal extends every clean source at least two labels earlier**, under growing
faults. -/
theorem clean_source_proposal_parent_before_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x p : Fin sp.n} {r s i u : Nat}
    (hx : x ∈ H (tr.time r)) (hpH : p ∈ H (tr.time i))
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hsource : (∃ CV, AC.FastLockAt tr.projAC x r s B CV) ∨ AC.SlowLockAt tr.projAC x r s B)
    (hs : cleanLabel sp a + sp.k + 2 ≤ s) (hsu : s + 2 ≤ u) (hrb : tr.time r ≤ b)
    (hR : drainTime sp a ≤ sp.ts u) {ell : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ell.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts u) (hib : tr.time i ≤ b) : Anc (tr.HonestBlocksAt H) B d.head := by
  have hm := hp.run.time_mono
  have hi0 := hp.run.time_nonneg i
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have hv : sp.ts (((v + 1 : Nat) : Int) - 1) = sp.ts v := by congr 1; push_cast; ring
  have hsucc := AC.ts_succ v (sp := sp)
  have hcut {m : Nat} (hm : cleanLabel sp a + sp.k + 2 ≤ m) : cutZ sp.toParams g ≤ sp.ts m :=
    hp.clean_window_timing_at hm m (by omega)
  have hgz := ProtocolBlocks.lt_cutZ sp g
  have hgv := hcut (show cleanLabel sp a + sp.k + 2 ≤ v by omega)
  obtain ⟨hPhi, hPhiU⟩ := Compose.Growing.frameIn_at hp.run hp.noColl hpH hci
  -- a clean lock write is extended by the later votes, and supported at its own label
  have votes {y : Fin sp.n} {q m : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))}
      (hy : y ∈ H (tr.time q)) (hqb : tr.time q ≤ b) (hmf : cleanLabel sp a + sp.k + 2 ≤ m)
      (hD : (∃ CV, AC.FastLockAt tr.projAC y q m D CV) ∨ AC.SlowLockAt tr.projAC y q m D)
      {z : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
      (he : Compose.Growing.HVoteAt tr H z j e) (hjb : tr.time j ≤ b) (hme : m < e.msg.slot) :
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
    obtain ⟨hz, ell', hc⟩ := Compose.Growing.hVoteAt_iff.1 he
    rcases hD with ⟨CV, hD⟩ | hD
    · exact hp.fast_source_votes_before_at hy hD hmf hqb j hjb z hz ell' e hc hme
    · exact hp.slow_source_votes_before_at hy hD hmf hqb j hjb z hz ell' e hc hme
  have ordered {y y' : Fin sp.n} {q q' m m' : Nat} {D D' : AC.Blk sp.n (List (FG.Att sp.n))}
      (hy : y ∈ H (tr.time q)) (hqb : tr.time q ≤ b) (hmf : cleanLabel sp a + sp.k + 2 ≤ m)
      (hD : (∃ CV, AC.FastLockAt tr.projAC y q m D CV) ∨ AC.SlowLockAt tr.projAC y q m D)
      (hy' : y' ∈ H (tr.time q')) (hqb' : tr.time q' ≤ b) (hmm : m ≤ m')
      (hD' : (∃ CV, AC.FastLockAt tr.projAC y' q' m' D' CV) ∨ AC.SlowLockAt tr.projAC y' q' m' D') :
      Compatible (tr.HonestBlocksAt H) D D' := by
    obtain ⟨O', OV', hO', hDO'⟩ := Compose.Growing.lock_below_origin_at hp.run hp.noColl hy' hD'
    rcases hmm.eq_or_lt with rfl | hmm
    · obtain ⟨O, OV, hO, hDO⟩ := Compose.Growing.lock_below_origin_at hp.run hp.noColl hy hD
      exact Compose.Growing.compatible_of_anc_both hU hDO hDO'
        (hp.sources_same_label_compatible_at hy hy' hO hO' hqb hqb' (hcut hmf))
    obtain ⟨z, j, hz, hj, e, he, hes, W, hW, hWr, hOW⟩ : ∃ z j, z ∈ H (tr.time q') ∧ j ≤ q' ∧
        ∃ e, AC.VoteAt tr.projAC z j e ∧ e.msg.slot = m' ∧
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg O' := by
      have hts := hcut (hmf.trans hmm.le)
      rcases hO' with hO' | hO'
      · obtain ⟨z, hz, j, hj, e, he, _, hes, hOH⟩ :=
          ProposalImpl.result_supporter_at hp hy' hO' .refl hqb' hts
        exact ⟨z, j, hz, hj.le, e, he, hes, hOH⟩
      · exact (hp.optimistic_supporter_at hy' hqb' (ProtocolBlocks.gbar_le_of_cutZ_le sp hts) hO').2
    obtain ⟨W', hW', hWr', hDW⟩ := votes hy hqb hmf hD
      (Compose.Growing.hVoteAt_iff.2 ⟨hp.run.antitone (hm hj) hz, he⟩) ((hm hj).trans hqb')
      (hes ▸ hmm)
    obtain rfl : W' = W := hU.1 hW' hW (hWr'.trans hWr.symm)
    exact AC.anc_total hU hDW (hDO'.trans hOW)
  have hdom := hp.clean_source_proposal_domain_before_at hx hpH hsource hs (by omega) hrb hR
    hci hcall hd hti hib
  have hbounds : Compose.Growing.CommitteeBoundsFrom tr H (Generic.dictOfTime sp cm) v b := by
    refine ⟨fun m c hm h1 hcb _ => ?_, fun m c hm h0 hcb _ => ?_⟩
    all_goals have hvm := hcut (show cleanLabel sp a + sp.k + 2 ≤ m by omega)
    · exact KernelProof.faultBoundK_late_at hp (by linarith) (by linarith) (by linarith) h1 hcb
    · rw [hp.committeeFacts.hsize m]
      exact hp.committee_cs2_at (by linarith) (h0.trans hcb) (by linarith [AC.gbar_nonneg g]) hcb
  refine Compose.Growing.proposal_walk_passes_from hp.run hp.noColl
    (Compose.Growing.sleepyServiceFrom_of_reset hp.run hp.sync.toAC hp.catchUp (by linarith))
    hpH hci hcall hd hti hib v.succ_pos le_rfl (by rw [hv]; linarith)
    (le_max_of_le_left (by rw [hv]; linarith)) (hdom.symm.imp_left (·.1))
    (fun hBt => hdom.imp_left fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U
      hU hPhi hPhiU hBt h hPhi.rooted.1)
    (Or.inl fun z q e he hes hqb => votes hx hrb hs hsource he hqb (by omega))
    (fun l hl hlive D hD => ?_) hp.committeeFacts hbounds
  obtain ⟨w, q, hw, hqt, hD⟩ := Compose.Growing.lockWithin_iff.1 hD
  -- a live lock expires at most `k` slots after its label, so its label is clean
  have hlf : cleanLabel sp a + sp.k + 2 ≤ l.slot := by
    have hwf := Compose.locksWF_state (hp.run.upTo hi0) (hp.noColl.upTo _) hpH i
    rw [RunTrace.upTo_state_of_le hm le_rfl] at hwf
    have hcap := hwf.cap hl
    have hsl := (AC.ts_le_iff_le_slot sp hi0 _).1 hti.ge
    rw [drainTime_eq] at hR
    have := (AC.ts_le_iff sp).1 hR
    change sp.slot (tr.time i) ≤ l.expiry at hlive
    rw [cleanLabel_eq]
    omega
  rcases le_total l.slot s with h | h
  · exact ordered hw (hqt.trans hib) hlf hD hx hrb h hsource
  · exact (ordered hx hrb hs hsource hw (hqt.trans hib) h hD).symm

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
