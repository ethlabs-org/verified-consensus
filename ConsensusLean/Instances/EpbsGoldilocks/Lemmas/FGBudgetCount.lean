module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The fault counts of the Sleepy and Outage regimes

The two readiness counts that the Sleepy and Outage regimes give for faulty validators.
`Lemmas.StockFacts` turns them into the facts about the quorum rule. -/

public section

namespace Consensus.EpbsGoldilocks.FGBudget

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Sleepy participation at the horizon: fewer than half the validators are faulty there. -/
theorem sleepy_faultCount_half {a : Time}
    (hs : ((epbsSystem ep V).pt r).SleepyOn (epbsContract ep).params.θ
      ((epbsSystem ep V).cDur (epbsContract ep) r) ((epbsSystem ep V).aheadDur (epbsContract ep) r)
      a r.2.horizon) (ha : a ≤ r.2.horizon) :
    2 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
  classical
  have hs := hs r.2.horizon ha le_rfl
  let W := (epbsSystem ep V).aheadDur (epbsContract ep) r
  let q := r.2.point.retain (r.2.point.lookAhead W r.2.horizon)
  let c := (epbsSystem ep V).cDur (epbsContract ep) r
  change (1 / 2 : ℚ) * ((q.readyAt c r.2.horizon).card + q.faultCount r.2.horizon : ℚ) <
    (q.readyAt c r.2.horizon).card at hs
  have hW : (0 : Time) ≤ W := by
    change (0 : Time) ≤ ((5 : Nat) : Time) * r.1.ΔAC
    have := r.1.ΔAC_pos
    positivity
  have hd : r.2.point.lookAhead W r.2.horizon = r.2.horizon := by
    change min (r.2.horizon + W) r.2.point.horizon = r.2.horizon
    exact min_eq_right (by change r.2.horizon ≤ r.2.horizon + W; linarith)
  have hf : q.faultyAt r.2.horizon = r.2.point.faultyAt r.2.horizon := by
    change r.2.point.faultyAt (r.2.point.lookAhead W r.2.horizon) = _
    rw [hd]
  have hdisj : Disjoint (q.readyAt c r.2.horizon) (q.faultyAt r.2.horizon) := by
    rw [Finset.disjoint_left]
    intro v hv hvf
    exact (Finset.mem_filter.mp hv).2.1 hvf
  have hcard := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_univ (q.readyAt c r.2.horizon ∪ q.faultyAt r.2.horizon)
  have hfc : q.faultCount r.2.horizon = r.2.point.faultCount r.2.horizon := by
    change (q.faultyAt r.2.horizon).card = _
    rw [hf]; rfl
  rw [hfc] at hs
  have hR : (q.readyAt c r.2.horizon).card + r.2.point.faultCount r.2.horizon ≤
      Fintype.card V := by
    rw [← hfc]; change _ + (q.faultyAt r.2.horizon).card ≤ _; omega
  have h2 : r.2.point.faultCount r.2.horizon < (q.readyAt c r.2.horizon).card := by
    have : ((r.2.point.faultCount r.2.horizon : Nat) : ℚ) <
        ((q.readyAt c r.2.horizon).card : ℚ) := by linarith
    exact_mod_cast this
  omega

/-- Outage population readiness bounds the faulty validators below the FG quorum `⌈2n/3⌉`,
including at cuts without a C1 committee bound for the attesting signers. -/
theorem outage_faultCount_lt {T b₀ b₁ : Time} (h : OutagePolicy r T b₀ b₁) {t : Time}
    (ht : 0 ≤ t) (horizon : t ≤ r.2.horizon) :
    (r.2.point.faultyAt t).card < (2 * Fintype.card V + 2) / 3 := by
  classical
  let p := r.2.point
  let q := p.retain (p.lookAhead (5 * r.1.ΔAC) t)
  have hready := (h.2.2.1 t ht horizon).readyAbove (by change 0 ≤ (1 : ℚ) / 2; norm_num)
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r)
    (((epbsContract ep).params.η : Time) * r.1.ΔAC - 1)
  change (1 / 2 : ℚ) * (((q.readyAt c t).card : ℚ) + (q.faultyAt t).card) <
    ((q.readyAt c t).card : ℚ) at hready
  have hfr : (q.faultyAt t).card < (q.readyAt c t).card := by
    exact_mod_cast (show ((q.faultyAt t).card : ℚ) < (q.readyAt c t).card by linarith)
  have hdis : Disjoint (q.readyAt c t) (q.faultyAt t) := Finset.disjoint_left.mpr fun v hv =>
    (Finset.mem_filter.mp (show v ∈ Finset.univ.filter (fun v => q.Ready c v t) from hv)).2.1
  have hsum : (q.readyAt c t).card + (q.faultyAt t).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_univ _
  have htq : t ≤ p.lookAhead (5 * r.1.ΔAC) t :=
    le_min (le_add_of_nonneg_right (by have := r.1.ΔAC_pos; positivity)) horizon
  have hf : (p.faultyAt t).card ≤ (q.faultyAt t).card := Finset.card_le_card (p.faultyAt_mono htq)
  change (p.faultyAt t).card < _
  omega

end Consensus.EpbsGoldilocks.FGBudget

end
