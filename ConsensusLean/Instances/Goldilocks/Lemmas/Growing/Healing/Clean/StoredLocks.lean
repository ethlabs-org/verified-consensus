module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.StoredSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionMembers

public section

/-! # Protected stored locks at an independently honest observation

Each lock's provenance is recovered on the reader's prefix through the observation. Source
votes are then compared in the historical universe, without retaining a common writer cohort.
-/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- Protected stored locks compare when the reader is honest after all their completed cuts. -/
theorem clean_stored_locks_compatible_at {cm : Time → Finset (Fin sp.n)}
    {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (hle : ∀ q < i, tr.time q ≤ t)
    (hy : y ∈ H t) (htb : t ≤ b)
    {l m : AC.Lock} (hl : l ∈ (tr.projAC.state y i).locks)
    (hm : m ∈ (tr.projAC.state y i).locks)
    (hls : cleanLabel sp a + sp.k + 2 ≤ l.slot)
    (hms : cleanLabel sp a + sp.k + 2 ≤ m.slot)
    {B C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ tr.HonestBlocksAt H) (hBr : B.root = l.block)
    (hC : C ∈ tr.HonestBlocksAt H) (hCr : C.root = m.block) :
    Compatible (tr.HonestBlocksAt H) B C := by
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  have hst := Compose.projAC_state (hp.run.upTo ht).toLocalRun hy i
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr y hle, Trace.upTo_state tr.projAC y hle] at hst
  have write : ∀ {l : AC.Lock} {B : AC.Blk sp.n (List (FG.Att sp.n))},
      l ∈ (tr.projAC.state y i).locks → B ∈ tr.HonestBlocksAt H → B.root = l.block →
      ∃ D, Compose.Growing.LockWithin tr H D l.slot t ∧ Anc (tr.HonestBlocksAt H) B D := by
    intro l B hl hB hBr
    obtain ⟨L, hL, hLr, D, hD, hLD⟩ :=
      Compose.Growing.lock_write_at hp.run hp.noColl ht hle hy l (hst ▸ hl)
    obtain rfl : B = L := hU.1 hB ⟨y, i, t, ht, hle, hy, hL⟩ (hBr.trans hLr.symm)
    exact ⟨D, hD, hLD⟩
  have writes_compatible : ∀ {s s' : Nat} {D E : AC.Blk sp.n (List (FG.Att sp.n))},
      cleanLabel sp a + sp.k + 2 ≤ s → s ≤ s' → Compose.Growing.LockWithin tr H D s t →
      Compose.Growing.LockWithin tr H E s' t → Compatible (tr.HonestBlocksAt H) D E := by
    intro s s' D E hs hss hD hE
    have hts := hp.clean_window_timing_at (hs.trans hss) s' (by have := sp.two_le_k; omega)
    rcases hss.eq_or_lt with rfl | hss
    · obtain ⟨P, hP, hDP⟩ := hD.below_origin hp.run hp.noColl
      obtain ⟨O, hO, hEO⟩ := hE.below_origin hp.run hp.noColl
      obtain ⟨w, q, DV, hw, hqt, hP⟩ := Compose.Growing.originWithin_iff.1 hP
      obtain ⟨x, r, CV, hx, hrt, hO⟩ := Compose.Growing.originWithin_iff.1 hO
      exact Compose.Growing.compatible_of_anc_both hU hDP hEO
        (hp.sources_same_label_compatible_at hw hx hP hO (hqt.trans htb) (hrt.trans htb) hts)
    -- an honest vote for the later lock extends the earlier one
    obtain ⟨z, j, e, hzj, ⟨ell, he⟩, hjb, hes, Hd, hHd, heHd, hEHd⟩ :=
      healed_member_supporter_at hp hts (.of_lock (hs.trans hss.le) (hE.mono htb))
    obtain ⟨w, q, hw, hqt, hD⟩ := Compose.Growing.lockWithin_iff.1 hD
    obtain ⟨Hd', hHd', heHd', hDHd⟩ : AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
      rcases hD with ⟨CV, hD⟩ | hD
      · exact hp.fast_source_votes_before_at hw hD hs (hqt.trans htb) j hjb z hzj ell e he
          (by omega)
      · exact hp.slow_source_votes_before_at hw hD hs (hqt.trans htb) j hjb z hzj ell e he
          (by omega)
    obtain rfl : Hd' = Hd := hU.1 hHd' hHd (heHd'.trans heHd.symm)
    exact AC.anc_total hU hDHd hEHd
  obtain ⟨D, hD, hBD⟩ := write hl hB hBr
  obtain ⟨E, hE, hCE⟩ := write hm hC hCr
  refine Compose.Growing.compatible_of_anc_both hU hBD hCE ?_
  rcases le_total l.slot m.slot with h | h
  · exact writes_compatible hls h hD hE
  · exact (writes_compatible hms h hE hD).symm

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
