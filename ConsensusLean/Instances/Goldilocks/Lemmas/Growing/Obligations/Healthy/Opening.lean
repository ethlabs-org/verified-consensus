module
public import ConsensusLean.Instances.Goldilocks.Milestones.Contract
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HealedSafetyConditional
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyRepairTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Confirmed

public section

/-! # The repairing opening of a healed-safety query under growing faults

`healthy_bounded_repairing_opening_at`: the progress recurrence on `[ready, heal]` supplies an
opening, a proposal of a proposer ready at its slot start and still honest `Δ` later, within the
repair window. Every receiver ready at its update is then repaired
(`receiver_repair_of_opening_at`). -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation Blocks Shape

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]

/-- **The repairing opening**: the progress recurrence on `[ready, heal]` supplies an actual
opening of a proposer ready at its slot start and still honest `Δ` later, within the progress
window after the schedule's query. -/
theorem healthy_bounded_repairing_opening_at (Q : HealthyPreparationQueryAt S A V)
    (hb : Q.heal ≤ Q.bound)
    (hp : (Sys (goldilocks S) V).prog
      (shapeProgress (goldilocks S) V)
      (K S A) Q.cap Q.index
      Q.ready Q.heal Q.run)
    (D : HealthyRepairScheduleAt S A V Q) :
    Nonempty (HealthyRepairOpeningAt S A V Q D) := by
  classical
  have hcap : Q.cap ≠ .final := by rcases Q.nonfinal with h | h <;> simp [h]
  have hrec : PatternRecurrence Q.run.2.point Q.run.2.key
      (fun s => Q.run.2.sel (.proposer s))
          (goldilocks S (Model.pubOf Q.run.1)).skel.grid
      ⟨Pattern.single, Q.index, 1⟩
      ((Sys (goldilocks S) V).cDur (K S A) Q.run)
      Q.ready Q.heal := by
    simpa only [System.prog, shapeProgress, shapeHolds, goldilocksContract, ite_eq_right hcap,
      Model.sysExternal, System.cDur, System.pt, Sys, Model.sysOf, Model.Run.point] using hp
  have hq0 : 0 ≤ D.query := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans D.lower)))
  have hq : max Q.ready 0 ≤ D.query := max_le ((le_max_left _ _).trans D.lower) hq0
  have hd := Q.params.toParams.hΔ
  have hwin : D.query + (Q.index : Time) * (4 * Q.params.Δ) ≤ Q.heal := by
    linarith only [D.reserve, hd]
  have hbh : Q.heal ≤ Q.run.2.horizon := hb.trans Q.bound_le
  obtain ⟨s, hlo, hhi, hr⟩ := hrec D.query hq hwin (hwin.trans hbh)
  have htime : (goldilocks S (Model.pubOf Q.run.1)).skel.grid.slotTime s =
      Q.params.ts s := by
    change (s : Time) * (4 * Q.run.1.ΔAC) = 4 * Q.run.1.ΔAC * s
    ring
  rw [htime] at hlo hhi
  have hbound : Q.params.ts s ≤ D.query + 4 * (Q.index : Time) * Q.params.Δ := by
    change Q.params.ts s ≤ D.query + (Q.index : Time) * (4 * Q.params.Δ) at hhi
    linarith only [hhi]
  have hsΔ : Q.params.ts s + Q.params.Δ ≤ Q.run.2.horizon := by
    linarith only [hbound, D.reserve, hbh, hd]
  have hsb : Q.params.ts s ≤ Q.run.2.horizon := by linarith only [hsΔ, hd]
  have hold : D.oldLabel < s := by
    exact_mod_cast (AC.ts_lt_iff Q.params).mp
      (lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans D.lower))) hlo)
  obtain ⟨k, P, hheld, hP, ht, hlabel, hnode⟩ := duty_proposal_run_at S A V Q.run Q.hn Q.valid
    Q.noCollision (hold := Q.params.Δ) (Nat.zero_lt_of_lt hold) hsb
    (by simpa [Pattern.single, Model.Run.point] using hr 0)
  obtain ⟨hservice, hdrain, hlate, -⟩ := healthy_opening_timing D.lower hlo hbound D.reserve hb
  exact ⟨{ toRepairOpening := ⟨s, k, P, hdrain, hlate, hservice, hold, hlabel, hP,
             proposal_accepted_at (simTraceAt_goldilocksRun S Q.run.2 Q.hn Q.valid)
               (noCollRun_simTraceAt S Q.run.2 Q.hn Q.valid Q.noCollision) (ht ▸ hnode.1) hP, ht,
             hheld⟩
           bounded := hbound }⟩

end Consensus.Goldilocks.Obligations.Growing

end
