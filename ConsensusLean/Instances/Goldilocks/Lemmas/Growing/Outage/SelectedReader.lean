module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCandidate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordLocks

public section

/-! # Bounded selected outage reader frames

Record writes name held blocks. The retained AC run supplies the lock order;
bounded store geometry supplies persistence and the reader's actual frame.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

/-- The retained AC lock order holds in the actual bounded reader frame. -/
theorem lockInv_state_by_with {y : Fin sp.n} {m : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (hm : ∀ k < m, tr.time k ≤ t) (hy : y ∈ H t) :
    AC.LockInv (tr.HonestBlocksAt H) (tr.state y m).ac (Node.frame (tr.state y m)) := by
  have hr := D.acRun.upTo ht0
  have hs := selected_ac_state_by D ht0 hm hy
  obtain ⟨E, hE, hEr, -⟩ := RecordLocks.recOK_iff.mp (RecordLocks.good_iff.mp
    (SleepyKernel.held_good_state D.hrun D.coherent D.geometry ht0 hth hm hy)).1
  have hEU : E ∈ tr.HonestBlocksAt H := ⟨y, m, t, ht0, hm, hy, hE⟩
  refine AC.lockInv_iff.mpr ⟨E, hEU, hEr, fun hFE =>
    ⟨hE, D.geometry.lift_anc y m t ht0 hth hm hy _ _ hFE hE⟩, fun l hl X hX hXr => ?_⟩
  rw [← hs] at hl
  rcases AC.state_reachable sp hr.localRun hy m with h0 | ⟨Φ, τ, hreach, _⟩
  · obtain ⟨v, hv⟩ := AC.voteStart_iff.mp (hr.vstart y)
    rw [h0, hv] at hl
    exact absurd hl (Set.notMem_empty l)
  · obtain ⟨_, _, hi⟩ := AC.lockInv_of_reachable D.coherent (hr.vstart y) hreach
    obtain ⟨E', hE', hEr', _, hlocks⟩ := AC.lockInv_iff.mp hi
    obtain rfl : E' = E := D.coherent.1 hE' hEU (hEr'.trans (hs ▸ hEr.symm))
    exact hlocks l hl X hX hXr

/-- Source-compatible candidates and the anchor at the bounded selected reader. -/
theorem reader_frame_by_with (hinv : ∀ i, OutageLockInvWith D i)
    {y : Fin sp.n} {m : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (hm : ∀ k < m, tr.time k ≤ t) (hy : y ∈ H t)
    (τ : Time) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBP : Anc (tr.HonestBlocksAt H) B D.P) :
    Compatible (tr.HonestBlocksAt H) (Node.frame (tr.state y m)).F B ∧
      (B ∈ (Node.frame (tr.state y m)).tree →
        (Node.frame (tr.state y m)).Anc B
            (AC.getAnchor sp (tr.state y m).ac (Node.frame (tr.state y m)) τ) ∨
          B ∈ (Node.frame (tr.state y m)).viableTree (Node.frame (tr.state y m)).tree) := by
  have hΦ := D.geometry.frameOK y m t ht0 hth hm hy
  refine ⟨compatible_of_anc_right D.coherent hBP
    ((hinv m).caches y m t le_rfl ht0 hth hm hy).1, fun hBt => ?_⟩
  have hsrc := rows_sourced_signed_with D y hth hm
    (fun x k hk hx => (hinv m).sources x k hk hx)
  rcases held_candidate_of_rows_with D ht0 hth hm hy hsrc
    (fun _ h => compatible_of_anc_right D.coherent hBP h) hBt with h | h
  · exact Or.inl (h.trans ((AC.anc_getAnchor hΦ
      ((lockInv_state_by_with D ht0 hth hm hy).liveBlocks_chain D.coherent hΦ
        fun _ hX => ⟨y, m, t, ht0, hm, hy, hX.1⟩)).2 _ (Or.inr rfl)))
  · exact Or.inr h

end Consensus.Goldilocks.Compose.Growing

end
