module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResetSuppliers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Next
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LockWriter
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut

public section

/-! # High-origin vote transfer with explicit domain and earlier-vote inputs

The induction supplies viability and strictly earlier votes. The carries are those of the reset
service (`carry_of_senders`, `honest_votes_carry_reset_at`), and all counts are charged at the
consuming cast.
-/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- Once the held-target domain is established, first or next transfer extends the origin. -/
theorem high_vote_extends_of_domain_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {i j k : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x i j B)
    (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) (hkb : tr.time k ≤ b) (hj : j < e.msg.slot)
    (hvi : Anc (tr.HonestBlocksAt H) B ell.frame.F ∨
      B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot))
    (hprior : ∀ z q e', q < k → Compose.Growing.HVoteAt tr H z q e' →
      j < e'.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hrun := hp.run
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hp.noColl
  have hx := hrun.antitone (le_max_right _ _) ho.1
  have ⟨hPhi, hPhiU⟩ := Compose.Growing.frameIn_at hrun hp.noColl hy hc.1
  rcases hvi with hBf | hvi
  · obtain ⟨⟨Hd, hHd, hHdr, hfHd⟩, _⟩ :=
      Compose.Growing.cast_head_fcRoot_at hrun hp.noColl hy hc
    exact ⟨Hd, hPhiU hHd, hHdr, hBf.trans (hfHd.mono hPhiU)⟩
  have hF := (hPhi.rooted.2 B hvi.1.1).mono hPhiU
  have hts := (Compose.Growing.cast_time_at hrun hp.noColl hy hc).1
  have hcut := hp.cutZ_le_ts_of_highOrigin_at ho
  have hcutl : ∀ {u : Nat}, j ≤ u → cutZ sp.toParams g ≤ sp.ts u := fun hu =>
    hcut.trans ((AC.ts_le_iff sp).mpr (by exact_mod_cast hu))
  have hck := (hcutl hj.le).trans hts
  -- the slot committees from the origin's label on are bounded at the cast
  have hgsl : ∀ {u : Nat}, j ≤ u → AC.gbar g ≤ sp.ts u := fun hu =>
    ProtocolBlocks.gbar_le_of_cutZ_le sp (hcutl hu)
  have hsb : ∀ {u : Nat}, u ≤ e.msg.slot → sp.ts u ≤ b := fun hu =>
    (((AC.ts_le_iff sp).mpr (by exact_mod_cast hu)).trans hts).trans hkb
  have hPK := hp.committeeFacts.hP
  have hTK := hp.committeeFacts.committeeTAt hrun hp.noColl
  have he : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) k e.msg.slot B := by
    intro z q hq hz e' hv hs
    exact hprior z q e' hq (Compose.Growing.hVoteAt_iff.2 ⟨hz, hv⟩) (by omega)
  by_cases hs : e.msg.slot = j + 1
  · obtain ⟨_, D, CV, _, hfl, hBD⟩ := ProposalImpl.highOrigin_raw_head_at hrun hp.noColl ho
    have hgj : g ≤ sp.ts j := (AC.le_gbar g).trans (hgsl le_rfl)
    have carry := carry_of_senders hp hcut hy hc hs (CV := CV) fun v hv => by
      obtain ⟨hvs, ⟨q, hxq, hsend, hq1, hq2⟩, Hv, -, hHvr, hDHv, hacc⟩ :=
        fastLock_writer_at hac.localRun hac.vstart hx hfl v hv
      exact ⟨hvs, ⟨x, q, hxq, hsend, hq1, hq2⟩, Hv, hHvr, hF.trans (hBD.trans hDHv),
        hacc.imp_right fun ⟨q, hq⟩ => ⟨x, q, hq⟩⟩
    exact AC.Growing.first_transfer_stored hac _
      (fun t => AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hPK t)
      (AC.CommitteeTAt.upTo hrun.antitone hTK) hp.committeeFacts.hsize hx hfl hBD hy hc hs
      (reset_syncACAt hp hgj) carry
      (faultBoundK_late_at hp (hgsl le_rfl) (hsb (by omega)) hck le_rfl hkb)
      (hp.committee_cs2_at (hgsl (by omega)) (hsb (by omega)) (hrun.time_nonneg k) hkb)
      (Or.inl (by simpa only [← hs] using hvi)) (by simpa only [hs] using he)
  · obtain ⟨m, hm⟩ : ∃ m, e.msg.slot = m + 1 := ⟨e.msg.slot - 1, by omega⟩
    have hmk : sp.ts m + sp.Δ ≤ tr.time k := by
      rw [hm, AC.ts_succ] at hts
      linarith [sp.toParams.hΔ]
    have hall : ∀ z q e', z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e' → e'.msg.slot = m →
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B := by
      rintro z q e' hz ⟨ell', hc'⟩ hs'
      have hqk : q < k := by
        by_contra hn
        have hle := (Compose.Growing.cast_time_at hrun hp.noColl hz hc').2
        rw [hs'] at hle
        rw [hm, AC.ts_succ] at hts
        linarith [hrun.time_mono (not_lt.1 hn), sp.toParams.hΔ]
      exact hprior z q e' hqk (Compose.Growing.hVoteAt_iff.2 ⟨hz, ell', hc'⟩) (by omega)
    exact AC.Growing.next_transfer_from hac _ hPK hTK hp.committeeFacts.hsize hy hc hm hall
      (hp.half_committee_at (hcutl (by omega)) hmk hkb)
      (honest_votes_carry_reset_at hp hy hc hm (hcutl (by omega)) hall hF)
      (faultBoundK_late_at hp (hgsl (by omega)) (hsb (by omega)) hck le_rfl hkb)
      (hp.committee_cs2_at (hgsl (by omega)) (hsb (by omega)) (hrun.time_nonneg k) hkb)
      (Or.inl (by simpa only [← hm] using hvi)) (by simpa only [hm] using he)

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
