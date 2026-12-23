module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.SupplierFrames
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Update
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks Healing: post-reset duty suppliers

The calls and reports that a post-reset duty reads: every awake joined honest node runs the update
(`update_call_of_awake`), and a live report candidate compatible with every other candidate gives an
actual report extending it (`report_of_compatible_candidate_of_run`). -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {K : AC.CommitteeDict sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF a : Time}

/-- Every awake honest node executes the joined update, whether or not its tick signs. -/
theorem update_call_of_awake {ini}
    (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {u : Nat}
    (hawake : tr.awake y (sp.ts u + 6 * sp.Δ))
    (hjoin : ∀ i, tr.time i = sp.ts u + 6 * sp.Δ →
      AC.joined sp (tr.projAC.state y i) (tr.time i)) :
    ∃ j ell, AC.UpdateAt tr.projAC y j u ell := by
  have hDelta := sp.toParams.hΔ
  have hts : 0 ≤ sp.ts u := by simp only [ACParams.ts]; positivity
  obtain ⟨j, x, fgDue, hg⟩ := hrun.tick_of_awake y hy (sp.ts u + 6 * sp.Δ)
    (by linarith) ⟨4 * (u : Int) + 6, by simp only [ACParams.ts]; ring⟩ hawake
  obtain ⟨hc, ht⟩ := tick_first_cut hg
  exact ⟨j, _, Compose.projAC_callAt.2 hc, rfl, ht, hjoin j ht⟩

set_option linter.unusedVariables false in
/-- A live report candidate compatible with every other candidate supplies an actual report
extending it. -/
theorem report_of_compatible_candidate_of_run
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini) (hnoColl : Compose.NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y j ell) (hcall : ell.call = .toFG)
    (hjoin : AC.joined sp (tr.projAC.state y j) (tr.time j))
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPg : P.root ≠ sp.genesisRoot)
    (hPc : P ∈ AC.toFGCandidates sp (tr.projAC.state y j) ell.frame (tr.time j))
    (hcompat : ∀ C ∈ AC.toFGCandidates sp (tr.projAC.state y j) ell.frame (tr.time j),
      Compatible (tr.HonestBlocks H) C P) :
    ∃ r ell' R, AC.ToFGAt tr.projAC y r ell' R ∧ tr.time r ≤ tr.time j ∧
      Anc (tr.HonestBlocks H) P R := by
  have hr := (Compose.goldilocks_ac_projection_from hrun hnoColl).localRun
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hr hy hc
  have hsub : AC.toFGCandidates sp (tr.projAC.state y j) ell.frame (tr.time j) ⊆
      ell.frame.tree := fun _ h => h.1.1
  obtain ⟨C, hC⟩ := AC.exists_deepest hPhi hsub ⟨P, hPc⟩
  have hCc := AC.deepest_mem hC
  have hPC : ell.frame.Anc P C := AC.anc_of_isDeepest hPhi hCc hPc (hsub hPc)
    ((hcompat C hCc.1).symm.imp
      (ProtocolBlocks.Frame.anc_tree_of_anc_U hr.coherent hPhi hPhiU (hsub hPc) · (hsub hCc.1))
      (ProtocolBlocks.Frame.anc_tree_of_anc_U hr.coherent hPhi hPhiU (hsub hCc.1) · (hsub hPc)))
  refine ⟨j, ell, C, ⟨hc, hcall, ?_⟩, le_rfl, hPC.mono hPhiU⟩
  change (AC.acToFG sp (tr.projAC.state y j) ell.frame (tr.time j)).2 = some C
  simp only [AC.acToFG, hjoin, not_true_eq_false, ↓reduceIte, AC.fgSource_of_fast hPhi hC]

end Consensus.Goldilocks.Healing

end
