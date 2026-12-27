module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Seed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SeedRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResetSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # One reset seed held at every later independently honest call -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g a b : Time}

/-- A bounded high seed is held at every later honest call above its finalized tip. -/
theorem ResetPremisesUpTo.reset_seed_held_at_call_at
    (hp : ResetPremisesUpTo tr H proposer dg g a b) :
    ∃ v r l S, HighOrigin tr H g v r l S ∧ tr.time r ≤ a + 4 * (sp.k : Time) * sp.Δ ∧
      tr.time r ≤ b ∧
      ∀ y c (ell : ACLabel (goldilocksNode sp)), y ∈ H (tr.time c) →
        tr.projAC.CallAt y c ell → a + 4 * (sp.k : Time) * sp.Δ + sp.Δ ≤ tr.time c →
        tr.time c ≤ b →
        Anc (tr.HonestBlocksAt H) ell.frame.F S → S ∈ ell.frame.tree := by
  obtain ⟨v, r, l, S, hS, hra, hrb, _⟩ := hp.reset_seed_at
  refine ⟨v, r, l, S, hS, hra, hrb, ?_⟩
  intro y c ell hy hcall hac hcb hF
  exact Compose.Growing.SleepyKernel.high_origin_held_at_call
    (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl)
    hp.run.time_nonneg hp.run.time_mono hp.run.antitone
    (KernelProof.reset_syncACAt hp le_rfl)
    (fun _ _ hy hb hk => hp.restart_le_before_at hy (Compose.projAC_restartAt.mp hk) hb)
    (fun _ _ _ hx ha hq _ _ _ hy hc hg hF =>
      Consensus.Goldilocks.Growing.LocalRun.acCatchAt hp.run.toLocalRun
        hp.catchUp hx ha hq hy hc hg hF)
    (hp.cutZ_lt_start_at.trans_le (le_add_of_nonneg_right
      (mul_nonneg (by positivity) sp.toParams.hΔ.le))) hS hra hy hcall hac hcb hF

end Consensus.Goldilocks.Healing.Growing

end
