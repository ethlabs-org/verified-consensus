module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalDelivery
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LockWriter
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Confirmed
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResetSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.RowSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.PivotWalk
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Proposals after the growing reset

An older origin is passed by the generic walk (`Compose.Growing.proposal_walk_passes_from`): the
honest votes of the preceding slot extend it. The adjacent optimistic
origin uses historical release service, not survival of its original writer.
The source and retention induction contracts remain explicit dependencies.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a : Time}
variable {hold : Time}

/-- Every earlier high origin is below the bounded post-drain proposal head. -/
theorem ResetPremisesUpTo.reset_proposal_passes_at {b : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {i u : Nat} (hpH : p ∈ H (tr.time i))
    (hR : drainTime sp a ≤ sp.ts u) {ell : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ell.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts u) (hib : tr.time i ≤ b) :
    ∀ O, (∃ x r l, HighOrigin tr H g x r l O ∧ tr.time r < sp.ts u) →
      Anc (tr.HonestBlocksAt H) O d.head := by
  rintro O ⟨x, r, l, ho, hrt⟩
  have hm := hp.run.time_mono
  have ht0 := hp.run.time_nonneg i
  have hΔ := sp.toParams.hΔ
  have hac := Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl
  have hri : r < i := by
    by_contra hn
    linarith [hm (Nat.le_of_not_gt hn)]
  have hrb := (hm hri.le).trans hib
  have hlu := ProposalSources.origin_label_lt_at_proposal_at hp hpH hci hcall hti hib hri ho
  obtain ⟨s, rfl⟩ : ∃ s, u = s + 1 := ⟨u - 1, by omega⟩
  have hsucc : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := AC.ts_succ s
  obtain ⟨hPhi, hPhiU⟩ := Compose.Growing.frameIn_at hp.run hp.noColl hpH hci
  have below : Anc (tr.HonestBlocksAt H) O ell.frame.F →
      Anc (tr.HonestBlocksAt H) O d.head := fun hOF =>
    let ⟨hstart, hsQ⟩ := Compose.acProposal_start_anc_head hPhi hd
    hOF.trans (Anc.mono hPhiU ((hPhi.rooted.2 _ hstart).trans hsQ))
  rcases ProposalImpl.proposal_holds_old_at hp hpH hci hcall hd hti hib ho hrt with hOt | hOF
  swap
  · exact below hOF
  rcases ProposalImpl.held_high_origin_viable_at hp hpH hci hib ho hrb
      (by rw [hti]; exact (AC.ts_le_iff sp).mpr (by omega)) hOt with hV | hOF
  swap
  · exact below (hOF.mono hPhiU)
  have hcut : cutZ sp.toParams g ≤ sp.ts s :=
    (hp.cutZ_le_ts_of_highOrigin_at ho).trans ((AC.ts_le_iff sp).mpr (by omega))
  have hgz := ProtocolBlocks.lt_cutZ sp g
  by_cases hls : l < s
  · -- every vote of the preceding slot extends the origin
    have hs1 : sp.ts (((s + 1 : Nat) : Int) - 1) = sp.ts s := by congr 1; push_cast; ring
    have hbounds : Compose.Growing.CommitteeBoundsFrom tr H (Generic.dictOfTime sp cm) s b := by
      refine ⟨fun m c hm h1 hcb _ => ?_, fun m c hm h0 hcb _ => ?_⟩
      all_goals have hsm := (AC.ts_le_iff sp).mpr (show (s : Int) ≤ m by omega)
      · exact KernelProof.faultBoundK_late_at hp (by linarith) (by linarith) (by linarith) h1 hcb
      · rw [hp.committeeFacts.hsize m]
        exact hp.committee_cs2_at (by linarith) (h0.trans hcb) (by linarith [AC.gbar_nonneg g]) hcb
    refine Compose.Growing.proposal_walk_passes_from hp.run hp.noColl
      (Compose.Growing.sleepyServiceFrom_of_reset hp.run hp.sync.toAC hp.catchUp (by linarith))
      hpH hci hcall hd hti hib s.succ_pos le_rfl (by rw [hs1]; linarith)
      (le_max_of_le_left (by rw [hs1]; linarith)) (Or.inl hOt) (fun _ => Or.inr hV)
      (Or.inl fun z q e he hes hqb => ?_) (fun lock hl hlive D hD => ?_) hp.committeeFacts hbounds
    · obtain ⟨hz, ellq, hc⟩ := Compose.Growing.hVoteAt_iff.1 he
      exact hp.high_origin_votes_before_at q hqb x r l O ho hrb z ellq e hz hc (by omega)
    · -- a live lock expires at most `k` slots after its label, so its label is past the drain
      obtain ⟨w, q, hw, hqt, hD⟩ := Compose.Growing.lockWithin_iff.1 hD
      refine ProposalImpl.protected_source_compatible_high_origin_at hp hw hD ?_
        (hqt.trans hib) ho hrb
      have hwf := Compose.locksWF_state (hp.run.upTo ht0) (hp.noColl.upTo _) hpH i
      rw [RunTrace.upTo_state_of_le hm le_rfl] at hwf
      have hcap := hwf.cap hl
      have hsl := (AC.ts_le_iff_le_slot sp ht0 _).1 hti.ge
      rw [drainTime_eq] at hR
      have := (AC.ts_le_iff sp).1 hR
      change sp.slot (tr.time i) ≤ lock.expiry at hlive
      rw [cleanLabel_eq]
      omega
  · obtain rfl : l = s := by omega
    have hhigh : AC.HighLocksCompatible (tr.HonestBlocksAt H) (tr.projAC.state p i)
        (tr.time i) l O := by
      simpa only [Nat.add_sub_cancel] using
        hp.proposal_stored_locks_compatible_old_at hpH hR hci hcall hti hib ho hrb
    have hFO := (hPhi.rooted.2 O hOt).mono hPhiU
    have hx := hp.run.antitone (le_max_right _ _) ho.1
    obtain ⟨_, D, CV, _, hfl, hOD⟩ := ProposalImpl.highOrigin_raw_head_at hp.run hp.noColl ho
    rcases hfl with ⟨ell', C, ⟨_, _, ht, _⟩, _⟩ | hop
    · have ht' : tr.time r = sp.ts l + 6 * sp.Δ := ht
      linarith
    refine AC.Growing.ProposalSources.optimistic_first_proposal_anc_at hac hp.committeeFacts.hP
      (hp.committeeFacts.hsize l) (hp.committee_cs2_at (by linarith) (by linarith) ht0 hib) hx hop
      hOD hpH hci (AC.proposal_slot hti) hd ⟨hOt, Or.inl hV⟩ ?_ hhigh
    intro v hv
    obtain ⟨hvs, hsend, B, hB, hBr, hDB, hacc⟩ := fastLock_writer_at hac.localRun hac.vstart hx
      (Or.inr hop) v hv
    have hFB := hFO.trans (hOD.trans hDB)
    refine AC.Growing.heldAtProposal_of_writer_at hac.localRun hac.vstart
      (hp.sync.ac_service_at hp.run (AC.le_gbar g))
      (by linarith) (b := b) (by linarith) hpH hci hti (fun q hqi hrest => ?_) hvs hsend
      ⟨B, hB, hBr, hFB, ?_⟩
    · refine (restart_le_before_at hp (hp.run.antitone (hm hqi) hpH)
        (Compose.projAC_restartAt.mp hrest) ((hm hqi).trans hib)).trans_lt ?_
      rw [ProtocolBlocks.cutZ_eq] at hcut
      have := (AC.ts_le_iff sp).mp hcut
      exact (AC.ts_lt_iff sp).mpr (by omega)
    rcases hacc with hg | ⟨q, hqH, hq, hqt⟩
    · exact Or.inl hg
    by_cases hg : AC.gbar g ≤ tr.time q
    · exact Or.inr (Or.inl ⟨q, hqH, hq, hg, hqt⟩)
    · obtain ⟨k, hki, hak, hkt⟩ := Consensus.Goldilocks.Growing.LocalRun.acCatchAt
        hp.run.toLocalRun hp.catchUp hqH hq (not_le.mp hg)
        hpH hci (by rw [hti, hsucc]; linarith) hFB
      exact Or.inr (Or.inr ⟨k, hki, hak, by change tr.time k < _; linarith⟩)

end Consensus.Goldilocks.Healing.Growing

end
