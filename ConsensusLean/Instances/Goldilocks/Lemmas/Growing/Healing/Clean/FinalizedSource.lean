module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SourceOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LeftEntry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LowFinalized
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Seed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees

public section

/-! # Finalization compared with a clean raw source

The reader is honest at the supplied observation; only completed cuts are bounded by it.
-/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- Finalization of a reader honest at `t ≤ b` compares with a clean raw source. -/
theorem finalized_compatible_clean_source_at [sp.toParams.fg.StockRule]
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {r s n : Nat} {t : Time} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (AC.Vote sp.n)} (hx : x ∈ H (tr.time r))
    (hC : AC.ResultAt tr.projAC x r s C CV ∨ AC.OptimisticLockAt tr.projAC x r s C CV)
    (hs : cleanLabel sp a + 2 * sp.k + 1 ≤ s) (hrb : tr.time r ≤ b)
    (ht : 0 ≤ t) (hle : ∀ q < n, tr.time q ≤ t) (hy : y ∈ H t) (htb : t ≤ b) :
    Compatible (tr.HonestBlocksAt H) (tr.state y n).fg.F C := by
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  have hr := fg_reachable_at hp.run ht hle hy
  have hsub : (tr.state y n).fg.tree ⊆ tr.HonestBlocksAt H := fun _ h =>
    ⟨y, n, t, ht, hle, hy, h⟩
  by_cases hh : HZ tr H g + 1 ≤ (tr.state y n).fg.hj
  · obtain ⟨_, hJm, hFJ, ⟨W, hW, hWJ, _⟩, _⟩ := Store.cache_invariants _ _ _ _ hr
    obtain ⟨E, hE, hEr, hEW, hcase⟩ := ProtocolBlocks.J_entry_of_reachable hr hW
    obtain rfl : E = (tr.state y n).fg.J := hU.1 (hsub hE) (hsub hJm) (hEr.trans hWJ)
    rcases hcase with hg | ⟨hJh, hJT⟩
    · have hCx : C ∈ (tr.state x r).fg.tree := by
        rcases hC with ⟨ell, hu, hconf, _⟩ | hop
        · exact (frame_tree_subset_at hp.run hp.noColl hx hu.1).2 (AC.deepest_mem hconf).1.1
        · exact (hp.optimistic_supporter_at hx hrb (hp.gbar_le_ts_of_clean_at (by omega)) hop).1
      have hrx := fg_reachable_at hp.run (hp.run.time_nonneg r)
        (fun _ hq => hp.run.time_mono hq.le) hx
      have subx : (tr.state x r).fg.tree ⊆ tr.HonestBlocksAt H := fun _ h =>
        ⟨x, r, tr.time r, hp.run.time_nonneg r, fun _ hq => hp.run.time_mono hq.le, hx, h⟩
      have hgen := (Store.accepted_tree _ _ _ _ hrx).2.2.1
      have he := hU.1 (hsub hJm) (subx hgen) (congrArg (·.root) hg)
      have hJC := ((Store.accepted_tree _ _ _ _ hrx).2.2.2 C hCx).mono subx
      rw [← he] at hJC
      exact Or.inl ((hFJ.mono hsub).trans hJC)
    · obtain ⟨_, _, _, _, v, d, _, hdn, _, _, hor⟩ :=
        hp.left_entry_origin_or_covered_at ht hle hy htb hJm hJT (by omega) hEW
          (by have := ProtocolBlocks.hj_lt_h hr hW; omega)
      rcases hor with ⟨q, hqd, u, D, ho, hJD⟩ | ⟨-, hcov⟩
      · have hFD := (hFJ.mono hsub).trans hJD
        have hcomp := hp.clean_source_compatible_high_origin_at hx hC hs hrb ho
          ((hle q (by omega)).trans htb)
        rcases hcomp with h | h
        · exact AC.anc_total hU hFD h
        · exact Or.inl (hFD.trans h)
      · -- the clean source is a member of the healed family (its label is past the origin
        -- floor), compared with the member above `J` by S1
        obtain ⟨hc, C₀, s₀, h₀, -, hJC₀⟩ := coveredUpTo_iff.1 hcov
        have hCm : Compose.Growing.HealedOrigin tr H g (healedLockFloor sp a)
            (healedOriginFloor sp a) C s b :=
          Compose.Growing.HealedOrigin.of_origin
            (by simp only [healedOriginFloor, healedLockFloor]; omega)
            (Compose.Growing.originWithin_iff.2 ⟨x, r, CV, hx, hrb, hC⟩)
        exact Compose.Growing.compatible_of_anc_left
          (Compose.Growing.honestBlocksAt_coherent hp.run hp.noColl)
          ((hFJ.mono hsub).trans hJC₀) (hc.s1 C₀ s₀ C s h₀ hCm)
  · obtain ⟨v, q, u, D, ho, hqa, _⟩ := hp.reset_seed_at
    have hqb := hqa.trans hp.reset_le
    have hFD := hp.low_finalized_below_origin_at ht hle hy htb (by omega) ho hqb
    rcases hp.clean_source_compatible_high_origin_at hx hC hs hrb ho hqb with h | h
    · exact AC.anc_total hU hFD h
    · exact Or.inl (hFD.trans h)

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
