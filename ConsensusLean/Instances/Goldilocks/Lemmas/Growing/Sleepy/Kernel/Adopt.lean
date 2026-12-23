module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Later

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

/-- An unvetoed confirmation extending `P` leaves the record on a frame block
extending `P`. -/
theorem update_adopts_confirmation_at {sp : ACParams} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {P D : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {i s : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hu : AC.UpdateAt tr.projAC y i s ℓ)
    (hC : AC.getConfirmation sp (tr.state y i).ac ℓ.frame s = some D)
    (hv : ¬ AC.conflictsWithLock sp (tr.state y i).ac.locks ℓ.frame (tr.time i) D)
    (hPD : Anc (tr.HonestBlocksAt H) P D) :
    ∃ E ∈ ℓ.frame.tree, E.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
      Anc (tr.HonestBlocksAt H) P E := by
  have pre : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => run.time_mono hk.le
  obtain ⟨c, hc, hcl⟩ := Option.bind_eq_some_iff.1 hu.1.2
  obtain rfl : c = .ac ℓ := by
    cases c with
    | ac ℓ' => cases hcl; rfl
    | fg _ => cases hcl
  obtain ⟨hfr, hstep, -, -⟩ := run.cutLaw y i (.ac ℓ) ⟨hu.1.1, hc⟩ hy
  have hpost : tr.state y (i + 1) = tr.post i := by
    rw [Trace.state, ite_eq_left ⟨hu.1.1, by rw [hc]; exact Option.some_ne_none _⟩]
  have hHB : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
    rw [hfr]
    exact fun X hX => ⟨y, i, _, run.time_nonneg i, pre, hy, hX.1⟩
  obtain ⟨-, hcall, ht, hj⟩ := hu
  rw [projAC_state_at run hy] at hj
  classical
  have hrec : (tr.state y (i + 1)).ac.latestConfirmed =
      if AC.AncR ℓ.frame D (tr.state y i).ac.latestConfirmed then
        (tr.state y i).ac.latestConfirmed else D.root := by
    rw [hpost, show (tr.post i).ac = _ from (congrArg Prod.fst hstep).symm, hcall]
    exact Compose.acOnTick_update_record y ht hj hC hv
  have hDt : D ∈ ℓ.frame.tree := (AC.deepest_mem hC).1.1
  split_ifs at hrec with hA
  · obtain ⟨R, hR, hRr, hDR⟩ := hA
    exact ⟨R, hR, hRr.trans hrec.symm, hPD.trans (Anc.mono hHB hDR)⟩
  · exact ⟨D, hDt, hrec.symm, hPD⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
