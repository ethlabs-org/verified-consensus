module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledOwnProposal
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Accepted native anchors in the finality recurrence window -/

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Goldilocks.Dynasty.Simulation
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V}

/-- A ready selected duty constructs an actual adjacent own acceptance, with
its native tick position, projected readiness and release at the slot start retained. -/
theorem final_duty_own_released {cap : Capability} (Q : HealthyQueryAt S A V cfg cap)
    {s : Nat} {y : Fin (Fintype.card V)} (hs : 0 < s)
    (ht : Q.grid.slotTime s ≤ Q.run.2.horizon)
    (hsel : y ∈ Q.run.2.sel (.proposer s))
    (hr : Q.run.2.point.Ready Q.duration (Q.run.2.key y) (Q.grid.slotTime s)) :
    ∃ B q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace y q (q + 1) B ∧ B.slot = s ∧ B.proposer = y ∧
      Q.trace.time (q + 1) = Q.params.toParams.slotTime s ∧
      Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration y (Q.trace.time (q + 1)) ∧
      Q.trace.pos (q + 1) ≠ 0 ∧
      Q.run.2.releases (Q.run.2.key y) (blockObj Q.params B) (Q.params.ts s) := by
  have htime : Q.grid.slotTime s = Q.params.ts s := by
    change (s : Time) * (4 * Q.run.1.ΔAC) = 4 * Q.run.1.ΔAC * (s : Time)
    ring
  obtain ⟨i, he⟩ := final_duty_tick Q
    (by change 0 ≤ (s : Time) * (4 * Q.run.1.ΔAC)
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith [Q.run.1.ΔAC_pos])) ht hr
  rw [htime] at he
  have hk : Q.run.2.ownKey (Q.run.2.key y) = y := Q.run.2.key.symm_apply_apply y
  have hh : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.params.ts s) := by
    rw [← htime]
    exact hr.1
  have hc : 4 * Q.params.Δ ≤ Q.duration + 1 := by
    change 4 * Q.run.1.ΔAC ≤ 19 * Q.run.1.ΔAC + 1
    linarith [Q.run.1.ΔAC_pos]
  have hw : ∀ u, max 0 (Q.params.ts s - Q.duration - 1) ≤ u →
      u ≤ Q.params.ts s →
      (nativeACTrace S cfg.epochOf
        Q.run.2 Q.hn).awake (Q.run.2.ownKey (Q.run.2.key y)) u := by
    intro u hu hut
    rw [hk, nativeACTrace_awake_iff, nativeTrace_awake_iff]
    rw [htime] at hr ht
    exact ⟨hr.2 u hu hut, (le_max_left 0 _).trans hu, hut.trans ht⟩
  obtain ⟨B, q, ho, hb, hp, hτ, hpos, hrel⟩ := ready_scheduled_ownProposalAt_released S
    cfg.epochOf Q.run.2 Q.hn Q.valid Q.noCollision
    hs he (by rw [hk]; exact hsel) hh hc hw
  rw [hk] at ho hp
  have ht' : Q.trace.time (q + 1) = Q.params.toParams.slotTime s := hτ
  refine ⟨B, q, ho, hb, hp, ht', ?_, hpos, hrel⟩
  rw [ht']
  change Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration y (Q.params.ts s)
  rw [← htime]
  exact final_ready_projected Q ht hr

end Consensus.Goldilocks.Dynasty.FinalProgress
end
