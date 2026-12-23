module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HSSharedOfQuery
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HSSharedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyPreparationTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalResetPremises
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The finite reset envelope of a growing healthy query -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation Blocks Shape

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]

/-- **A high-source cover supplier of a healthy query** (the `hcover` of
`resetPremisesUpTo_of_reset_cover_at` at the query's bound): from every reset record up to `T` at
most the bound, inside the deep quarantine, with the drain of its reset `4Δ` before `T`, the
high-source cover through the bound. Supplied above Continuation (`healthy_query_cover_at`). -/
abbrev HealthyQueryCover (Q : HealthyPreparationQueryAt S A V) : Prop :=
  ∀ a T, Healing.Growing.ResetPremisesUpTo Q.trace Q.keys
      (runProposer S Q.run.2 Q.hn) (digestOf S Q.run.2) Q.gst
      (slowDur (K S A) Q.run.1 + (A.releaseGap : Time) * Q.params.Δ) a T
      (runCommittee S Q.run.2 Q.hn) (K S A).params.βK ((A.releaseGap : Time) * Q.params.Δ) →
    (∀ D, Q.params.deepDepth = some D →
      T ≤ Healing.cutZ Q.params.toParams Q.gst + 4 * D * Q.params.Δ) →
    Healing.drainTime Q.params a + 4 * Q.params.Δ ≤ T → T ≤ Q.bound →
    Healing.Growing.HighSourceCover Q.trace Q.keys Q.gst a Q.bound

/-- The parameter-only healing coefficient covers the reset envelope. -/
theorem healthy_preparation_reset_fit_at
    (Q : HealthyPreparationQueryAt S A V) :
    Q.ready + (healthyResetCoeff S Q.index : Time) * Q.params.Δ +
      (healthyResetSlack S Q.index : Time) ≤ Q.heal := by
  have h := healthy_heal_margin S A V Q.run Q.hn Q.cap Q.index Q.gst
    (M := healthyResetCoeff S Q.index)
    (by have := contract_heal_ge_reset S A Q.cap Q.index; omega)
  rw [healthyResetSlack_val, Nat.cast_zero]
  linarith

/-- Actual proposals from progress and finite healthy service supply a bounded reset. -/
theorem healthy_preparation_reset_at
    (Q : HealthyPreparationQueryAt S A V)
    (hb : Q.heal ≤ Q.bound)
    (hp : (Sys (goldilocks S) V).prog
      (shapeProgress (goldilocks S) V)
      (K S A) Q.cap Q.index Q.ready Q.heal Q.run)
    {sign : Fin Q.params.n → Time → Bool}
    (hcal : Q.trace.SignCalendarAt (runProposer S Q.run.2 Q.hn) (digestOf S Q.run.2) Q.keys sign)
    {Gs : Nat} (hgap : SignGapAt Q.params.toParams sign Gs 0)
    (hδG : 3 + (Gs + 3) / 4 ≤ Q.params.toParams.fg.δt)
    (hGs : (contract_catchUp S A : Nat) +
        (healthyResetCoeff S Q.index + 8 * S.k + 4 * (Q.index : Nat) + 34) + 3 + 5 * Gs ≤
      contract_heal S A Q.cap Q.index)
    (hGsT : 4 * A.fgSlots + A.releaseGap + Gs ≤ 4 * S.δt)
    (hcover : HealthyQueryCover S A V Q) :
    ∃ ΔF a, Healing.Growing.ResetPremisesUpTo Q.trace Q.keys
        (runProposer S Q.run.2 Q.hn)
        (digestOf S Q.run.2) Q.gst ΔF a Q.bound
        (runCommittee S Q.run.2 Q.hn) (K S A).params.βK
        ((A.releaseGap : Time) * Q.params.Δ) ∧
      a ≤ Q.ready + (healthyResetCoeff S Q.index : Time) * Q.params.Δ +
        (healthyResetSlack S Q.index : Time) + 5 * ((Gs : Time) * Q.params.Δ) := by
  have hΔ : 0 < Q.params.Δ := Q.params.toParams.hΔ
  have hGD : (0 : Time) ≤ (Gs : Time) * Q.params.Δ := by positivity
  have htimeout : 6 * Q.params.Δ + (0 + (Gs : Time) * Q.params.Δ) +
      (slowDur (K S A) Q.run.1 + (A.releaseGap : Time) * Q.params.Δ) ≤
      4 * Q.params.Δ * (S.δt : Time) := by
    have hd : 6 * Q.params.Δ + _ ≤ 4 * Q.params.Δ * (A.fgSlots : Time) := slowDur_delivery A Q.run.1
    have hc : (4 : Time) * A.fgSlots + A.releaseGap + Gs ≤ 4 * S.δt := by exact_mod_cast hGsT
    linarith [mul_le_mul_of_nonneg_right hc hΔ.le]
  -- the heal coefficient pays the reset, the opening and the signing wait
  have hBh := healthy_heal_margin S A V Q.run Q.hn Q.cap Q.index Q.gst
    (M := healthyResetCoeff S Q.index + 5 * Gs) (by omega)
  change Q.ready + _ * Q.params.Δ + 2 ≤ Q.heal at hBh
  push_cast at hBh
  have hr : (0 : Time) ≤ healthyResetSlack S Q.index := Nat.cast_nonneg _
  have hr0 : 0 ≤ Q.ready := by
    have : 0 ≤ (Sys (goldilocks S) V).cDur (K S A) Q.run :=
      mul_nonneg (Int.natCast_nonneg _) hΔ.le
    change 0 ≤ max Q.gst 0 + (Sys (goldilocks S) V).cDur (K S A) Q.run + 1
    linarith [le_max_right Q.gst 0]
  obtain ⟨a, -, hab, h⟩ := reset_premises_of_proposal_gap_at S A V Q
    (healthy_query_hsSharedUpTo_at S A V Q) le_rfl (Generic.voteLatency_zero_from
      (simTraceAt_goldilocksRun S Q.run.2 Q.hn Q.valid).toLocalRun) htimeout hcal hgap hδG
    (by
      have hG' : 5 * Gs + 9 ≤ 4 * S.δt + 4 * (Q.index : Nat) + 5 * A.signGap := by
        rw [contract_heal_val, healMargin_val, healthyResetCoeff_val] at hGs
        omega
      have hG' : (5 * (Gs : Time) + 9) ≤
          4 * (S.δt : Time) + 4 * ((Q.index : Nat) : Time) + 5 * (A.signGap : Time) := by
        exact_mod_cast hG'
      linarith [mul_le_mul_of_nonneg_right hG' hΔ.le, Int.add_one_le_iff.2 hΔ])
    (by linarith)
    (fun s₀ N hs₀ hN c hc hcN => by
      obtain ⟨x, hxl, hxr, k, P, hx, hP, _, hPs⟩ := healthy_preparation_gap_at S A V
        Q.run Q.hn Q.valid Q.noCollision Q.nonfinal (hb.trans Q.bound_le) hp
        (by rw [max_eq_left hr0]; exact hs₀) (by linarith) c hc hcN
      exact ⟨x, hxl, hxr, by rw [Q.params.slotTime_eq]; exact hx, k, P, hP, hPs⟩)
    hcover
  exact ⟨_, a, h, by linarith⟩

end Consensus.Goldilocks.Obligations.Growing

end
