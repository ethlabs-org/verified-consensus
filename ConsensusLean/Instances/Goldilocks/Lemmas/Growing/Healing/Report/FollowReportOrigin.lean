module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The actual candidate behind a historical report

The stored candidate and the selected raw block come from one provenance traversal.
The writer's honesty is needed only at that earlier write.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

/-- An actual report is below finality or has an honest historical fast or slow
write. The slow origin keeps its raw block and slot, without a later-head premise. -/
theorem toFG_write_or_finalized_origin_atWith
    {sp : ACParams} {proposer : Nat → Fin sp.n}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hto : AC.ToFGAt tr.projAC y i ell R) :
    (∃ a < i, ∃ j ellw D CV, y ∈ H (tr.time a) ∧
      tr.projAC.CallAt y a ellw ∧ D ∈ ellw.frame.tree ∧
      AC.FastLockAt tr.projAC y a j D CV ∧
      Anc (tr.HonestBlocksAt H) R (ellw.frame.viableAncestor D)) ∨
    Anc (tr.HonestBlocksAt H) R ell.frame.F ∨
    (∃ a < i, ∃ j D, y ∈ H (tr.time a) ∧
      AC.SlowLockAt tr.projAC y a j D ∧
      sp.slot (tr.time i) ≤ j + sp.k ∧ Anc (tr.HonestBlocksAt H) R D) := by
  have hm := hac.localRun.time_mono
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hs {a : Nat} (ha : tr.projAC.time a ≤ tr.projAC.time i) :
      (tr.projAC.upTo (tr.projAC.time i)).state y a = tr.projAC.state y a :=
    Trace.upTo_state tr.projAC y fun _ hk => (hm hk.le).trans ha
  obtain ⟨hΦ, hsub⟩ := AC.frameIn_of_callAt hr hy ((Trace.upTo_callAt _).mpr ⟨le_rfl, hto.1⟩)
  obtain ⟨-, ⟨A, hA, hRA⟩ | ⟨-, _, -, hR⟩⟩ := AC.toFG_source_below_lock_or_finalized hΦ hto.2.2
  swap
  · exact Or.inr (Or.inl (Anc.mono hsub hR.2.1))
  -- the report is below a live lock block `B`, which is below the selection of the lock's write
  obtain ⟨l, hl, B, hB, hBr, hslot, rfl⟩ := AC.mem_liveLockBlocks_of_wf hΦ
    (hs le_rfl ▸ AC.locksWF_state hr hac.vstart hy i) hA
  obtain ⟨a, hai, ellw, D, ha, hD, ho, L, hL, hLr, hLD⟩ :=
    AC.lock_selection_candidate_provenance hr hac.vstart hy i l (hs le_rfl ▸ hl)
  obtain rfl : L = B := hac.localRun.coherent.1 hL (hsub hB) (hLr.trans hBr.symm)
  obtain ⟨hat, ha⟩ := (Trace.upTo_callAt _).mp ha
  have hya := hac.localRun.antitone hat hy
  have hRD := (Anc.mono hsub (hRA.trans (AC.viableAncestor_anc hΦ hB).2)).trans hLD
  rcases ho with ⟨-, CV, ho⟩ | ⟨-, ellu, C, hu, hC, hE⟩
  · exact Or.inl ⟨a, hai, l.slot, ellw, D, CV, hya, ha, hD, ((AC.upTo_fastLockAt hm).mp ho).2, hRD⟩
  · rw [hs hat] at hC hE
    obtain ⟨hΦw, hsubw⟩ := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg a)).localRun
      hya ((Trace.upTo_callAt _).mpr ⟨le_rfl, ha⟩)
    exact Or.inr (Or.inr ⟨a, hai, l.slot, D, hya,
      ⟨ellu, C, ((AC.upTo_updateAt hm).mp hu).2, hC, hE⟩, hslot,
      hRD.trans ((AC.viableAncestor_anc hΦw hD).2.mono hsubw)⟩)

end Consensus.Goldilocks.Healing.Growing

end
