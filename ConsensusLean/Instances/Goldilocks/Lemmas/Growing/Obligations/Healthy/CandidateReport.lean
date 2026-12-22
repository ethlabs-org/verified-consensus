module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Supplier
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Ancestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset

public section

/-! # Reports at a reading cut, under growing faults

At a call of a node honest then, a live report candidate compatible with every other candidate
is extended by an actual report at or before the call. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- **A live report candidate compatible with every other candidate gives an actual report**
extending it, by the call, for a node honest at the call (`report_of_compatible_candidate_of_run`
on the prefix through the call). -/
theorem report_of_compatible_candidate_of_run_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y j ell)
    (hcall : ell.call = .toFG) (hjoin : AC.joined sp (tr.projAC.state y j) (tr.time j))
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPg : P.root ≠ sp.genesisRoot)
    (hPc : P ∈ AC.toFGCandidates sp (tr.projAC.state y j) ell.frame (tr.time j))
    (hcompat : ∀ C ∈ AC.toFGCandidates sp (tr.projAC.state y j) ell.frame (tr.time j),
      Compatible (tr.HonestBlocksAt H) C P) :
    ∃ r ell' R, AC.ToFGAt tr.projAC y r ell' R ∧ tr.time r ≤ tr.time j ∧
      Anc (tr.HonestBlocksAt H) P R := by
  have hd := hrun.time_nonneg j
  have hst : (tr.upTo (tr.time j)).projAC.state y j = tr.projAC.state y j := by
    rw [RunTrace.upTo_projAC]
    exact Trace.upTo_state tr.projAC y (fun _ hk => hrun.time_mono hk.le)
  have hc' : (tr.upTo (tr.time j)).projAC.CallAt y j ell := by
    rw [RunTrace.upTo_projAC]
    exact (Trace.upTo_callAt_of_le _ le_rfl).mpr hc
  have hU : ∀ X ∈ ell.frame.tree, X ∈ (tr.upTo (tr.time j)).HonestBlocks (H (tr.time j)) :=
    fun X hX => ⟨y, hy, j, by
      rw [RunTrace.upTo_state_of_le hrun.time_mono le_rfl]
      exact (frame_tree_subset_at hrun hnc hy hc).2 hX⟩
  obtain ⟨r, ell', R, hto, hrt, hPR⟩ := Healing.report_of_compatible_candidate_of_run
    (hrun.upTo hd) (hnc.upTo _) hy hc' hcall (by rw [hst]; exact hjoin) hPg
    (by rw [hst]; exact hPc)
    (fun C hC => by
      rw [hst] at hC
      exact (hcompat C hC).imp (RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd (hU P hPc.1.1))
        (RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd (hU C hC.1.1)))
  have hrj : tr.time r ≤ tr.time j := hrt
  exact ⟨r, ell', R, (toFGAt_upTo_iff hrun.time_mono hrj).mp hto, hrj,
    hPR.mono (RunTrace.honestBlocks_upTo_subset hrun.time_mono hd)⟩

end Consensus.Goldilocks.Healing.Growing

end
