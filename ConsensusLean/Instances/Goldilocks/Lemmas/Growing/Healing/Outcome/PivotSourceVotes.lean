module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Floor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.ProposalStartSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.OldSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.ViableEntry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.ProposalEntry
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SlowVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.FastVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift

public section

/-! # Proposal start support at independently honest cuts

Local lock provenance is read on the proposer's retained prefix. Source-vote
retention and historical origin comparisons retain their own writing cuts.
-/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- The proposal root is genesis, below a bounded pre-slot historical origin, or, under the
high-source cover, below a healed member of a label strictly below the proposal slot. -/
private theorem reset_proposal_root_source_or_healed_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {u i : Nat} (hpH : p ∈ H (tr.time i))
    (hR : drainTime sp a ≤ sp.ts u)
    {ell : ACLabel (goldilocksNode sp)}
    (hci : tr.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hti : tr.time i = sp.ts u) (hib : tr.time i ≤ b) :
    ell.frame.F.root = sp.genesisRoot ∨
      (∃ v r l O, HighOrigin tr H g v r l O ∧ tr.time r < sp.ts u ∧ tr.time r ≤ b ∧
        Anc (tr.HonestBlocksAt H) ell.frame.F O) ∨
      (HighSourceCover tr H g a b ∧ ∃ C s, HealedMemberBefore tr H g a b C s i ∧ s < u ∧
        Anc (tr.HonestBlocksAt H) ell.frame.F C) := by
  have ht := hp.run.time_nonneg i
  have hi : ∀ q < i, tr.time q ≤ tr.time i := fun _ hq => hp.run.time_mono hq.le
  rw [Outcome.frame_of_call hp.run hpH hci]
  rcases finalized_genesis_or_below_source (fg_reachable_at hp.run ht hi hpH)
    (Compose.Growing.honest_blocks_coherent hp.run hp.noColl)
    (fun _ hX => ⟨p, i, tr.time i, ht, hi, hpH, hX⟩)
    (fun O =>
      (∃ v r l, HighOrigin tr H g v r l O ∧ tr.time r < sp.ts u ∧ tr.time r ≤ b) ∨
      (HighSourceCover tr H g a b ∧ ∃ s, HealedMemberBefore tr H g a b O s i ∧ s < u))
    (fun E hE C hET hEh hEC hlt => by
      rcases hp.proposal_entry_below_old_or_healed_at hpH hci hcall hti hib hE hET hEh hEC hlt
        with ⟨O, hO, hEO⟩ | ⟨hc, M, s, hM, hsu, hEM⟩
      · exact ⟨O, Or.inl hO, hEO⟩
      · exact ⟨M, Or.inr ⟨hc, s, hM, hsu⟩, hEM⟩)
    (fun hlow => by
      obtain ⟨v, r, l, O, ho, hrb, _, hrt⟩ := hp.reset_seed_before_slot_at hR
      exact ⟨O, Or.inl ⟨v, r, l, ho, hrt, hrb⟩,
        hp.low_finalized_below_origin_at ht hi hpH hib hlow ho hrb⟩) with
    hg | ⟨O, ⟨v, r, l, ho, hrt, hrb⟩ | ⟨hc, s, hM, hsu⟩, hfO⟩
  · exact Or.inl (congrArg Block.root hg)
  · exact Or.inr (Or.inl ⟨v, r, l, O, ho, hrt, hrb, hfO⟩)
  · exact Or.inr (Or.inr ⟨hc, O, s, hM, hsu, hfO⟩)

/-- Actual bounded casts extend the start of a drained operational proposal. -/
theorem proposal_start_supported_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {u i : Nat} (hpH : p ∈ H (tr.time i)) (hR : drainTime sp a ≤ sp.ts u)
    {ellp : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ellp) (hcall : ellp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ellp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts u) (hib : tr.time i ≤ b)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {elly : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j elly e) (hes : e.msg.slot = u) (hjb : tr.time j ≤ b) :
    Anc (tr.HonestBlocksAt H) d.start
      (AC.getHead sp e.readPoint elly.frame (tr.time j)
        (elly.frame.viableTree (AC.voteDomain sp e.readPoint elly.frame u))
        (AC.mergedVoteView sp e.readPoint elly.frame u) ((u : Int) - 1)) := by
  have hac := Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl
  have hPhi := Outcome.frame_realized hp.run hpH hci
  have hPhiU := Outcome.frame_tree_subset hp.run hpH hci
  have hPsi := Outcome.frame_realized hp.run hy hcy.1
  have hPsiU := Outcome.frame_tree_subset hp.run hy hcy.1
  have hd0 := hp.run.time_nonneg i
  have hhead := hPsiU (AC.getHead_mem hPsi
    (T := elly.frame.viableTree (AC.voteDomain sp e.readPoint elly.frame u))
    (fun _ h => AC.voteDomain_subset_tree h.1) e.readPoint (tr.time j)
    (AC.mergedVoteView sp e.readPoint elly.frame u) ((u : Int) - 1))
  have hheadr := (Compose.Growing.castAt_spec_at hp.run hp.noColl hy hcy).2.2.2
  rw [hes] at hheadr
  refine proposal_start_supported_of_sources hac hac.localRun.coherent hpH hR hd hti hPhi hPhiU hy
    hcy hes hPsi hPsiU ?_ ?_ fun r hri s D horig hlo hlt => ?_
  · generalize AC.getHead sp e.readPoint elly.frame (tr.time j) _ _ _ = Hd at hhead hheadr ⊢
    have extend {B} (h : AC.VoteExtends (tr.HonestBlocksAt H) e.msg B) :
        Anc (tr.HonestBlocksAt H) B Hd := by
      obtain ⟨W, hW, hWr, hBW⟩ := h
      exact hac.localRun.coherent.1 hW hhead (hWr.trans hheadr) ▸ hBW
    rcases hp.reset_proposal_root_source_or_healed_at hpH hR hci hcall hti hib with
      hg | ⟨x, r, l, O, ho, hOld, hrb, hfO⟩ | ⟨hc, C, s, hC, hsu, hfC⟩
    · exact ProposalImpl.genesis_root_anc_at hp.run hp.noColl (hPhiU hPhi.rooted.1) hg hhead
    · have hri : r < i := hp.run.time_mono.reflect_lt (hOld.trans_eq hti.symm)
      have hlu := ProposalSources.origin_label_lt_at_proposal_at hp hpH hci hcall hti hib hri ho
      exact hfO.trans (extend (hp.high_origin_votes_before_at j hjb x r l O ho hrb y elly e hy hcy
        (by omega)))
    · exact hfC.trans (extend (hc.s2 C s hC.healedOrigin y j e
        (Compose.Growing.hVoteAt_iff.2 ⟨hy, elly, hcy⟩) hjb (by omega)))
  · have hlocks := Compose.proposal_locks_slot_of (hp.run.upTo hd0) (hp.noColl.upTo _) hpH
      (s := u) (i := i) (ℓp := ellp) (d := d) (pay := pay) (K := Generic.dictOfTime sp cm)
    simp only [RunTrace.upTo_projAC, Compose.Growing.projAC_upTo_state hp.run le_rfl,
      RunTrace.upTo_state_of_le hp.run.time_mono le_rfl] at hlocks
    rw [Compose.Growing.projAC_state_at hp.run hpH]
    refine hlocks ((Trace.upTo_callAt _).mpr ⟨le_rfl, hci⟩) hcall hd hti
      (AC.CommitteePAt.upTo hp.run.time_mono hp.run.antitone hp.committeeFacts.hP _)
      (hp.committee_cs2_at (hp.gbar_le_ts_of_clean_at ?_) (hti ▸ hib) hd0 hib)
    rw [Healing.drainTime_eq] at hR
    have := (AC.ts_le_iff sp).1 hR
    rw [Healing.cleanLabel_eq]
    push_cast at this
    omega
  · have hrb := (hp.run.time_mono hri.le).trans hib
    have hpr := hp.run.antitone (hp.run.time_mono hri.le) hpH
    rcases horig with ⟨CV, hf⟩ | hslow
    · exact hp.fast_source_votes_before_at hpr hf hlo hrb j hjb y hy elly e hcy (by omega)
    · exact hp.slow_source_votes_before_at hpr hslow hlo hrb j hjb y hy elly e hcy (by omega)

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
