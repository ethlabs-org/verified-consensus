module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCount
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Regimes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.HolderReady
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected extending majority at the first restored label

The AC committee count is charged at the window end. Selected FG certificate
weights play no role in this restored-vote count.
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

/-- The restored slot has an extending majority at every charge through the
window end, from the all-cut invariant and actual selected AC ticks. -/
theorem restored_majority_at_r_at_with
    (hinv : ∀ i, OutageLockInvWith D i)
    (hcall : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧
      sp.ts D.r + sp.Δ ≤ tr.time i) :
    ∀ d ≤ D.z, ExtendingMajorityAt tr H D.K D.P D.r d := by
  have hσ := D.hσ
  have hrk := D.hrk
  have hΔ := sp.toParams.hΔ
  have hrK := ts_le_ts (sp := sp) hrk.2
  have hjr := ts_le_ts (sp := sp) (show D.j₀ ≤ D.r by omega)
  have hrz : sp.ts D.r + sp.Δ ≤ D.z := D.hzc _ (by linarith) hcall
  have hext : ∀ x ∈ D.A₀, ∀ k e, HVoteAt tr H x k e → e.msg.slot = D.r →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := fun x hx k e hv hs =>
    (hinv (k + 1)).votes x k (Nat.lt_succ_self k) e hv (by omega) (by omega) (Or.inr hx)
  refine fun d hd => ExtendingMajorityAt.anti_time D.hrun.antitone hd ?_
  rw [extendingMajorityAt_iff]
  have hA : D.K.committee D.r ∩ D.A₀ ⊆ ExtendingCastersAt tr H D.P D.r D.z := by
    intro x hx
    obtain ⟨haw, hjn⟩ := restored_holder_ready D hx.2 hcall
    obtain ⟨k, e, hv, hs, -⟩ := vote_of_awake_joined_at_with D
      (D.hrun.antitone hrz (D.hA₀ hx.2)) hx.1 haw hjn
    exact extendingCastersAt_iff.2 ⟨D.hA₀ hx.2, k, e, hv, hs, hext x hx.2 k e hv hs⟩
  have hO : D.K.committee D.r ∩ OpponentsAt tr H D.P D.r D.z ⊆
      D.K.committee D.r ∩ ((H D.z)ᶜ ∪ D.W) := by
    rintro x ⟨hxK, hx⟩
    refine ⟨hxK, (opponentsAt_iff.1 hx).imp_right ?_⟩
    rintro ⟨hxz, k, e, hv, hs, hne⟩
    obtain ⟨hxk, ℓ, hc⟩ := hVoteAt_iff.mp hv
    have hsl := (SleepyKernel.castAt_spec_at D.hrun D.acRun hxk hc).2.1
    have hte := (SleepyKernel.cast_head_fcRoot_at D.hrun D.acRun hxk hc).2
    have hts := (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg k) D.r).mpr (by omega)
    rw [hs] at hte
    have hcallk : tr.IsCall x k := ⟨_, projAC_callAt.mp hc.1⟩
    exact (D.hawake x (tr.time k) (by linarith [D.ha])
      (D.hzc _ (by linarith) ⟨x, k, hxk, hcallk, le_rfl⟩) hxz
      (D.hrun.awake_of_call x k hxk hcallk)).resolve_left fun h => hne (hext x h k e hv hs)
  obtain ⟨x, i, hx, hc, ht⟩ := hcall
  exact (Set.ncard_le_ncard hO).trans_lt ((D.hopponentsK D.r (by omega) hrk.2
    ⟨x, i, hx, hc, by linarith⟩).trans_le (Set.ncard_le_ncard hA))

end Consensus.Goldilocks.Compose.Growing

end
