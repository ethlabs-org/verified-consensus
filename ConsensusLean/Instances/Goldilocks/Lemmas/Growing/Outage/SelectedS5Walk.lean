module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected-law read-point lock compatibility -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

/-- Read-point locks, including the cast's optimistic lock, stay compatible. -/
theorem readPoint_liveLockBlocks_compatible_at_with {i : Nat} (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e)
    (hpos : 0 < sp.slot (tr.time i)) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBP : Anc (tr.HonestBlocksAt H) B D.P) :
    ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B := by
  intro L hL
  have hU := D.coherent
  have hm := D.hrun.time_mono
  have hcall : tr.IsCall y i := ⟨_, projAC_callAt.mp hc.1⟩
  obtain ⟨hΦ, hΦU⟩ := SleepyKernel.frameIn_at D.hrun D.acRun hy hc.1
  obtain ⟨l', hl', B₀, hB₀, hB₀r, _, rfl⟩ := AC.mem_liveLockBlocks hΦ hL
  obtain ⟨B', hB', hB'r, h⟩ := AC.readPoint_locks_provenance_strict
    (D.acRun.upTo (D.hrun.time_nonneg i)) hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hpos l' hl'
  obtain rfl : B₀ = B' := hΦ.coherent.1 hB₀ hB' (hB₀r.trans hB'r.symm)
  refine compatible_of_anc_right hU hBP
    (compatible_of_anc_left hU ((AC.viableAncestor_anc hΦ hB₀).2.mono hΦU) ?_)
  rcases h with ⟨l, hl, B₁, hB₁, hB₁r, hanc⟩ | ⟨B₁, CV, hfl, hcut, hanc⟩
  · rw [Trace.upTo_state tr.projAC y (fun k hk => hm hk.le),
      SleepyKernel.projAC_state_at D.hrun hy] at hl
    obtain ⟨L', hL', hL'r, hcomp⟩ := hinv.locks_at_call le_rfl hy hcall l hl
    obtain rfl : B₁ = L' := hU.1 (hΦU hB₁) (SleepyKernel.mem_honestBlocksAt D.hrun hy hL')
      (hB₁r.trans hL'r.symm)
    exact compatible_of_anc_left hU (hanc.mono hΦU) hcomp
  · have hfl : AC.FastLockAt tr.projAC y i (sp.slot (tr.time i)) B₁ CV :=
      Or.inr ((AC.upTo_optimisticLockAt hm).mp hfl).2
    refine compatible_of_anc_left hU (hanc.mono hΦU)
      (fastLock_compatible_at_with D hinv.toOutageVoteInvWith hy hfl
        (fun v hv hvH => ?_) fun hsK => D.hzc _ ?_ ⟨y, i, hy, hcall, le_rfl⟩)
    · obtain ⟨j, hj, e', hve, he'⟩ := hcut v hv hvH
      obtain ⟨hjd, hve⟩ := AC.upTo_voteAt.mp hve
      exact ⟨j, hj, e', hVoteAt_iff.mpr ⟨D.hrun.antitone hjd hvH, hve⟩, he'⟩
    · linarith [fastLockAt_time_le_with D hfl, ts_le_ts (sp := sp) hsK]

end Consensus.Goldilocks.Compose.Growing

end
