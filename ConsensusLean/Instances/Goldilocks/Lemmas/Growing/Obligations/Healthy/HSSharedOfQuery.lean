module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.PSync
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HSSharedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationService
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The shared HS premises of a healthy run under growing faults

The shared HS premises on the canonical growing trace with the time-indexed honest keys:

* `healthy_query_hsSharedUpTo_at`: the shared HS premises of a healthy query through its bound, at
  the release hold `R·Δ_AC` and the FG delay `Δ_F + R·Δ_AC`;
* `FinalQueryAt.hsSharedUpTo_at`, `FinalQueryAt.slowDur_delivery_at`: the final query's
  instance. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation Obligations
open Shape Blocks

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]

/-- At the horizon the selected committee is nonempty and cannot be entirely faulty. -/
theorem honestKeys_nonempty_of_committee {P : Goldilocks.Params} {H : Time → Set (Fin P.n)}
    {cm : Time → Finset (Fin P.n)} {g b : Time} {β : ℚ}
    (hc : Generic.CommitteeFaultsUpTo (P := P) β cm H g b) (hβ : β ≤ 1 / 2)
    (hgb : max g 0 ≤ b) (hpos : 0 < (cm b).card) : (H b).Nonempty := by
  by_contra hn
  have h := hc b b hgb le_rfl ((le_max_right _ _).trans hgb) le_rfl (Finset.card_pos.mp hpos)
  rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.compl_empty, Set.inter_univ,
    Set.ncard_coe_finset] at h
  have hp : (0 : ℚ) < (cm b).card := by exact_mod_cast hpos
  linarith [mul_le_mul_of_nonneg_right hβ hp.le]

/-- **The shared HS premises of a healthy query through its bound** under growing faults, at GST
`Q.gst`, the release hold `R·Δ_AC` of the contract's release gap `R = A.releaseGap` and the FG delay
`Δ_F + R·Δ_AC` (`Δ_F = slowDur (K S A) E`), with the network's attestation service there
(`signed_row_service_psync_at` at `A.release_liveness`), the rise timeout
`6Δ + Δ_F + R·Δ ≤ 4Δ·δ_t` (`slowDur_delivery` and
`ContractAssumptions.fgSlots_releaseGap_signGap_le`), and the digest of the run. -/
theorem healthy_query_hsSharedUpTo_at (Q : HealthyPreparationQueryAt S A V) :
    Healing.Growing.HSSharedUpTo Q.trace Q.keys (digestOf S Q.run.2) Q.gst
      (slowDur (K S A) Q.run.1 + (A.releaseGap : Time) * Q.params.Δ) Q.bound
      ((A.releaseGap : Time) * Q.params.Δ) := by
  have hp := slowDur_pos (K S A) Q.run.1
  have hΔ : 0 < Q.params.Δ := Q.params.toParams.hΔ
  have hR : (0 : Time) ≤ (A.releaseGap : Time) * Q.params.Δ :=
    mul_nonneg (Nat.cast_nonneg _) hΔ.le
  have hd : 6 * Q.params.Δ + slowDur (K S A) Q.run.1 ≤ 4 * Q.params.Δ * (A.fgSlots : Time) :=
    slowDur_delivery A Q.run.1
  have hc : 4 * (A.fgSlots : Time) + (A.releaseGap : Time) ≤ 4 * (S.δt : Time) := by
    have := A.fgSlots_releaseGap_signGap_le
    exact_mod_cast (show 4 * A.fgSlots + A.releaseGap ≤ 4 * S.δt by omega)
  have hnr := healthy_preparation_noRestart_at Q.run Q.hn Q.valid Q.bound_le Q.healthy.awake
  exact ⟨noCollRun_simTraceAt S Q.run.2 Q.hn Q.valid Q.noCollision,
    simTrace_genesis_root_ok S Q.run.2 Q.hn,
    healthy_preparation_service_at Q.run Q.hn Q.valid Q.noCollision Q.healthy.sync
      (signed_row_service_psync_at S Q.run.2 Q.hn Q.valid
        (releaseGapAt_of_assumptions A (Model.pubOf Q.run.1) Q.hn)
        (slowDur_pos _ _) Q.bound_le
        ((Model.sysOf_arrives_iff _ (Model.sysOf_log_slow _) _ _).mp Q.healthy.slow))
      (fun _ => Q.healthy.awake) (by linarith) (by linarith),
    healthy_preparation_awake_at Q.run Q.hn Q.bound_le Q.healthy.awake,
    Q.healthy.faulty, Q.healthy.agree, Healing.Growing.noRestartUpTo_iff.mp hnr, by
      change 6 * Q.params.Δ + _ ≤ 4 * Q.params.Δ * (S.δt : Time)
      linarith [mul_le_mul_of_nonneg_left hc hΔ.le]⟩

namespace FinalQueryAt

variable {S A V}

/-- A final query as a healthy query with its horizon as bound. -/
abbrev toPreparation (Q : FinalQueryAt S A V) : HealthyPreparationQueryAt S A V :=
  { Q with
    cap := .available
    nonfinal := .inl rfl
    bound := Q.run.2.horizon
    bound_le := le_rfl }

/-- `healthy_query_hsSharedUpTo_at` for a final query, through its horizon. -/
theorem hsSharedUpTo_at
    (Q : FinalQueryAt S A V) :
    Healing.Growing.HSSharedUpTo Q.trace Q.keys (digestOf S Q.run.2) Q.gst
      (slowDur (K S A) Q.run.1 + (A.releaseGap : Time) * Q.run.1.ΔAC)
      Q.run.2.horizon ((A.releaseGap : Time) * Q.run.1.ΔAC) :=
  healthy_query_hsSharedUpTo_at S A V Q.toPreparation

/-- **The FG transport of a final query** at its FG gap: `6Δ + Δ_F ≤ 4Δ·fgSlots`. -/
theorem slowDur_delivery_at
    (Q : FinalQueryAt S A V) :
    6 * Q.params.Δ + slowDur (K S A) Q.run.1 ≤ 4 * Q.params.Δ * (A.fgSlots : Time) :=
  slowDur_delivery A Q.run.1

end FinalQueryAt

end Consensus.Goldilocks.Obligations.Growing

end
