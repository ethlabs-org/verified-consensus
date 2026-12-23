module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Sources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionMembers

public section

/-! # A clean source compared with a protected stored lock

The lock reader is honest at an observation after all completed cuts, not necessarily at the
next event. Provenance is recovered from exactly that finite prefix.
-/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- A clean raw source compares with a protected stored lock of an honest reader. -/
theorem clean_source_stored_lock_compatible_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {r s i : Nat} {t : Time} (hx : x ∈ H (tr.time r))
    (ht : 0 ≤ t) (hle : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) (htb : t ≤ b)
    {B C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hB : AC.ResultAt tr.projAC x r s B CV ∨ AC.OptimisticLockAt tr.projAC x r s B CV)
    (hs : cleanLabel sp a + 2 * sp.k + 1 ≤ s) (hrb : tr.time r ≤ b) {l : AC.Lock}
    (hl : l ∈ (tr.projAC.state y i).locks) (hls : cleanLabel sp a + sp.k + 2 ≤ l.slot)
    (hC : C ∈ tr.HonestBlocksAt H) (hCr : C.root = l.block) :
    Compatible (tr.HonestBlocksAt H) B C := by
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  have hst := Compose.projAC_state (hp.run.upTo ht).toLocalRun hy i
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr y hle, Trace.upTo_state tr.projAC y hle] at hst
  obtain ⟨L, hL, hLr, D, hD, hLD⟩ :=
    Compose.Growing.lock_write_at hp.run hp.noColl ht hle hy l (hst ▸ hl)
  obtain rfl : C = L := hU.1 hC ⟨y, i, t, ht, hle, hy, hL⟩ (hCr.trans hLr.symm)
  by_cases hsl : s ≤ l.slot
  · obtain ⟨O, hO, hDO⟩ := hD.below_origin hp.run hp.noColl
    obtain ⟨w, q, DV, hw, hqt, hO⟩ := Compose.Growing.originWithin_iff.1 hO
    exact Compose.Growing.compatible_of_anc_both hU .refl (hLD.trans hDO)
      (hp.clean_sources_compatible_at hx hw hB hO hs (hs.trans hsl) hrb (hqt.trans htb))
  · obtain ⟨w, q, hw, hqt, hD⟩ := Compose.Growing.lockWithin_iff.1 hD
    have hts := hp.clean_window_timing_at (s := s)
      (by have := sp.two_le_k; omega) s (by have := sp.two_le_k; omega)
    obtain ⟨z, j, e, hzj, ⟨ell, he⟩, hjb, hes, Hd, hHd, heHd, hBHd⟩ :=
      healed_member_supporter_at hp hts (.of_origin
        (by simp only [healedOriginFloor, healedLockFloor]; omega)
        (Compose.Growing.originWithin_iff.2 ⟨x, r, CV, hx, hrb, hB⟩))
    obtain ⟨Hd', hHd', heHd', hDHd⟩ : AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
      rcases hD with ⟨DV, hD⟩ | hD
      · exact hp.fast_source_votes_before_at hw hD hls (hqt.trans htb) j hjb z hzj ell e he
          (by omega)
      · exact hp.slow_source_votes_before_at hw hD hls (hqt.trans htb) j hjb z hzj ell e he
          (by omega)
    obtain rfl : Hd' = Hd := hU.1 hHd' hHd (heHd'.trans heHd.symm)
    exact AC.anc_total hU hBHd (hLD.trans hDHd)

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
