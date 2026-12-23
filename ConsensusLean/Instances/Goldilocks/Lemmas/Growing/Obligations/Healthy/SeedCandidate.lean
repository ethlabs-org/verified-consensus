module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LowFinalized
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ViableSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.High
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HeldRoots
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A guarded high seed supplies current candidacy, under growing faults

`guarded_seed_ancestor_candidate_at_state_covered_at`: at a state of a reader honest at an
observation `t ≤ b`, every earlier cut at a time `≤ t`, a target held in the reader's frame,
compatible with a bounded high seed that is held whenever it is above finalization, and compatible
with every earlier high origin, is an ancestor candidate of the frame.

The store argument is `Store.guarded_seed_ancestor_candidate`. The fork-choice root compares
with the target by the state-level forms of the call-level root lemmas
`high_J_root_at_call_before_covered_at` and `low_root_of_held_seed_at_call_at` (the same
arguments, with the reader's honesty read at `t`); a seed below the head-height floor leaves an
entry at or past it below an earlier high origin, from a high floor's signed source
(`high_pred_signed_source_or_covered_before_at`). -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- The row labels of the signings read by a reader at `t` are below the slot after `t`. -/
private theorem guarded_row_bound {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (hle : ∀ r < i, tr.time r ≤ t) :
    ∀ W ∈ (tr.state y i).fg.tree, ∀ att ∈ W.fgPayload,
      ∀ z d, z ∈ H (tr.time d) → tr.SignAt z d att → d < i → ∀ r' l O,
        r' < d → HighOrigin tr H g z r' l O → l < sp.slot t + 1 := by
  intro W hW att ha z d hz hs hdi r' l O hrd ho
  obtain ⟨-, -, ⟨CV, ell, D, -, hfl, -⟩, -⟩ := ho
  have htl : sp.ts l ≤ tr.time r' := by
    rcases hfl with ⟨ell, C, ⟨-, -, htu, -⟩, -⟩ | ⟨ell, A, -, hsl, -⟩
    · change tr.time r' = sp.ts l + 6 * sp.Δ at htu
      linarith [sp.toParams.hΔ]
    · change sp.slot (tr.time r') = l at hsl
      exact (AC.ts_le_iff_le_slot sp (hp.run.time_nonneg r') l).2 (by omega)
  have := (AC.ts_le_iff_le_slot sp ht l).1 (htl.trans (hle r' (by omega)))
  omega

/-- **A comparable bounded high seed, held whenever it is above finalization, supplies current
candidacy**, at a state of a reader honest at a read time `t ≤ b`, every earlier cut at a time
`≤ t`, for a target compatible with the earlier high origins and, under the high-source cover, the
healed members up to the slot of `t`. A local signed entry witnesses any higher floor. -/
theorem guarded_seed_ancestor_candidate_at_state_covered_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y v : Fin sp.n} {i q m : Nat} {t : Time} (ht : 0 ≤ t) (hle : ∀ r < i, tr.time r ≤ t)
    (hy : y ∈ H t) (htb : t ≤ b) {P S : AC.Blk sp.n (List (FG.Att sp.n))}
    (hPt : P ∈ (Node.frame (tr.state y i)).tree) (hseed : HighOrigin tr H g v q m S)
    (hqb : tr.time q ≤ b)
    (hhold : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F S → S ∈ (tr.state y i).fg.tree)
    (hPS : Compatible (tr.HonestBlocksAt H) P S)
    (hcompare : CompatibleWithOrigins tr H g a b i (sp.slot t) P) :
    (Node.frame (tr.state y i)).AncestorCandidate P := by
  have hrun := hp.run
  have hnc := hp.noColl
  have hreach := fg_reachable_at hrun ht hle hy
  have hPy := hPt.1
  have hSs := Outcome.high_origin_mem_at hrun hnc hseed
  have hq := hrun.antitone (le_max_right _ _) hseed.1
  have hlq : ∀ r < q, tr.time r ≤ tr.time q := fun _ hr => hrun.time_mono hr.le
  have hU := Compose.Growing.honest_blocks_coherent hrun hnc
  have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, i, t, ht, hle, hy, hX⟩
  have hanc {A C : AC.Blk sp.n (List (FG.Att sp.n))} (h : Anc (tr.HonestBlocksAt H) A C)
      (hC : C ∈ (tr.state y i).fg.tree) : (tr.state y i).fg.Anc A C :=
    Store.anc_of_anc_universe hreach hU hsub h hC
  have hcomp {A B : AC.Blk sp.n (List (FG.Att sp.n))}
      (hc : Compatible (tr.HonestBlocksAt H) A B) (hA : A ∈ (tr.state y i).fg.tree)
      (hB : B ∈ (tr.state y i).fg.tree) : Compatible (tr.state y i).fg.tree A B :=
    hc.imp (hanc · hB) (hanc · hA)
  have hSy : S ∈ (tr.state y i).fg.tree := by
    rcases hPS with hPS | hSP
    · exact hhold ((hPt.2.mono hsub).trans hPS)
    · by_cases he : S = P
      · exact he ▸ hPy
      · exact (Anc.mem (hanc hSP hPy) he).1
  refine Store.guarded_seed_ancestor_candidate hreach hPt
    (fun hSy => congrArg (·.h) (σ_eq_honest_at hrun hnc (hrun.time_nonneg q) hlq hq ht hle hy
      hSs hSy).symm)
    (Outcome.high_of_anc_at hrun hnc hseed (hrun.time_nonneg q) hlq hq hSs .refl)
    (fun h => hhold (h.mono hsub)) (fun hlow => ?_) (hcomp hPS hPy hSy)
    (fun _ hhigh => hcomp (hp.high_J_root_J_compatible_covered_at ht hle hy htb (by omega) hcompare)
      (Store.cache_invariants _ _ _ _ hreach).2.1 hPy)
    (Origin := fun E => E ∈ (tr.state y i).fg.tree ∧
      ∃ O, Compatible (tr.HonestBlocksAt H) P O ∧ Anc (tr.HonestBlocksAt H) E O) ?_ fun hf => ?_
  · have hFS := hp.low_finalized_below_origin_at ht hle hy htb hlow hseed hqb
    exact hanc hFS (hhold hFS)
  · rintro E ⟨hE, O, hPO, hEO⟩
    exact hcomp (Compose.Growing.compatible_of_anc_left hU hEO hPO.symm).symm hPy hE
  · obtain ⟨hcomp1, hcomp2⟩ := compatibleWithOrigins_iff.1 hcompare
    rcases high_pred_signed_source_or_covered_before_at hp hseed ht hle hy htb
        (u := sp.slot t + 1) (guarded_row_bound hp ht hle)
        (fun x r l B hri ho => hp.origins_compatible_at hseed hqb ho
          ((hle r hri).trans htb)) hf with
      ⟨x, r, l, O, E, hri, ho, -, hE, hEO, -, hEf, -⟩ | ⟨E, hE, hcov, hEf, -⟩
    · exact ⟨E, ⟨hE, O, hcomp1 x r l O hri ho, hEO⟩, E, hE, .refl, hEf⟩
    · obtain ⟨hc, C, s, hC, hsm, hEC⟩ := coveredBefore_iff.1 hcov
      exact ⟨E, ⟨hE, C, hcomp2 hc C s hC hsm, hEC⟩, E, hE, .refl, hEf⟩

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
