module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Frames
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.DeepQuarantine
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.ClientSteps

public section

/-! # Local provenance of an attestation's replay entry

The extraction uses only the signer's local execution. No reset, cache invariant,
or service premise is reconstructed for a retained cohort.
-/

namespace Consensus.Goldilocks.Healing.Growing.Outcome

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {tr : GoldilocksTrace sp}

/-- A high signed row by a signer honest at it and at `c_z` has an earlier high origin, honest at
its own write and at `c_z`. The snapshot height is used only as a numerical lower bound. The row
is signed before the deep quarantine ends (`hq`), so its high source is a fast-lock candidate
(`KernelProof.high_toFG_fast_at`), below the stored image of an earlier fast lock of the signer. -/
theorem high_row_source_at
    {H : Time → Set (Fin sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g : Time}
    {v : Fin sp.n} {d : Nat} {att : FG.Att sp.n}
    (hvz : v ∈ H (max (cutZ sp.toParams g) (tr.time d))) (hs : tr.SignAt v d att)
    (hh : HZ tr H g + 1 ≤ att.h) (hsnap : ∃ k, FirstCutAfter tr k (cutZ sp.toParams g))
    (hq : ResetPremisesUpTo.InQuarantine sp g (tr.time d)) :
    ∃ r < d, ∃ l O, HighOrigin tr H g v r l O ∧
      ∃ E ∈ (tr.state v r).fg.tree, (tr.state v r).fg.Anc E O ∧
        E.root = att.T ∧ ((tr.state v r).fg.σ E.root).h = att.h ∧
        ((tr.state v r).fg.σ E.root).Th = E.root := by
  have hm := hrun.time_mono
  have ht := hrun.time_nonneg d
  have hv := hrun.antitone (le_max_right _ _) hvz
  have hU := Compose.Growing.honest_blocks_coherent hrun hnc
  have hsub := RunTrace.honestBlocks_upTo_subset hm (H := H) ht
  have hr := (Compose.Growing.acRun_upTo hrun hnc ht).localRun
  have hle (k : Nat) : ∀ q < k, tr.time q ≤ tr.time k := fun _ hq => hm hq.le
  -- the report call before the signing, and the entry of its source `C`
  obtain ⟨d', rfl, -, ell, C, E, hto, -, hE, hEr, hEC, -, hET, hEh, hCh⟩ :=
    Healing.signAt_report_entry (hrun.upTo ht) hv ((RunTrace.upTo_signAt tr).mpr ⟨le_rfl, hs⟩)
  have hd't := hm d'.le_succ
  have hvd : v ∈ H (tr.time d') := hrun.antitone hd't hv
  rw [RunTrace.upTo_state_of_le hm hd't] at hE hEC hET hEh hCh
  replace hto := (toFGAt_upTo_iff hm hd't).mp hto
  have hcand := KernelProof.high_toFG_fast_at hrun hnc hsnap
    (hrun.antitone (max_le_max le_rfl hd't) hvz) hto (hCh ▸ hh) fun D hD => hd't.trans (hq D hD)
  rw [← Compose.Growing.projAC_state_at hrun hvd,
    ← Compose.Growing.projAC_upTo_state hrun hd't] at hcand
  obtain ⟨hCv, l, ⟨l₀, hl₀, B₀, hB₀, hB₀r, -, rfl⟩, hlb, hlf, -⟩ := hcand
  obtain ⟨r, hrd, CV, ellw, D, hcw, hfl, L, hL, hLr, hLO⟩ :=
    Healing.stored_fast_lock_provenance hr hrun.vstart hv d' l₀ hl₀ hlf
  have hrt := (hm hrd.le).trans hd't
  have hvr : v ∈ H (tr.time r) := hrun.antitone hrt hv
  replace hcw := ((Trace.upTo_callAt _).mp hcw).2
  replace hfl := ((AC.upTo_fastLockAt hm).mp hfl).2
  -- `C` is the stored image of the lock's block, below the image `O` of the written lock
  obtain ⟨hPhi, hPhiU⟩ := Compose.Growing.frameIn_at hrun hnc hvd hto.1
  obtain ⟨hvat, hva⟩ := AC.viableAncestor_anc hPhi hB₀
  obtain rfl : C = ell.frame.viableAncestor B₀ := hU.1 (hPhiU hCv.1) (hPhiU hvat) hlb.symm
  obtain rfl : L = B₀ := hU.1 (hsub hL) (hPhiU hB₀) (hLr.trans hB₀r.symm)
  have hOt := (frame_tree_subset_at hrun hnc hvr hcw).2 (AC.viableAncestor_anc
    (Compose.Growing.frameIn_at hrun hnc hvr hcw).1 (fastLockAt_frame_mem hfl hcw)).1
  have hEO := (honest_anc_of_store_anc_at (hrun.time_nonneg d') (hle d') hvd hEC).trans
    ((hva.mono hPhiU).trans (hLO.mono hsub))
  -- the entry in the store of the write
  have hr0 := hrun.time_nonneg r
  have hEt := mem_of_honest_anc_at hrun hnc hr0 (hle r) hvr hEO hOt
  have hEOst := store_anc_of_honest_anc_at hrun hnc hr0 (hle r) hvr hEO hOt
  have hσ := σ_eq_honest_at hrun hnc hr0 (hle r) hvr (hrun.time_nonneg d') (hle d') hvd hEt hE
  have hEh' := (congrArg FG.ChainState.h hσ).trans (hEh.trans hCh)
  have hj := Healing.joinedAt_of_fastLockAt (hrun.upTo ht) (hnc.upTo _) hv
    ((fastLockAt_upTo_iff hm hrt).mpr hfl)
  exact ⟨r, hrd.trans d'.lt_succ_self, l₀.slot, _, ⟨hrun.antitone (max_le_max le_rfl hrt) hvz,
    (joinedAt_upTo_iff hrt).mp hj, ⟨CV, ellw, D, hcw, hfl, rfl⟩, (hEh' ▸ hh).trans
      (Healing.h_le_of_store_anc (fg_reachable_at hrun hr0 (hle r) hvr) hEOst)⟩,
    E, hEt, hEOst, hEr, hEh', by rw [hσ, hET]⟩

end Consensus.Goldilocks.Healing.Growing.Outcome

end
