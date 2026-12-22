module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeldHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt

/-! # Healthy ready-reader safety from one drained opening -/

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {rh : Nat}

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

set_option backward.isDefEq.respectTransparency false in
theorem healedSafe_of_readPoint [ep.Stock] (htimeout : 3 * ep.fgSlots ≤ ep.timeout)
    (reset : AnyRule.ResetHealBudgetSupply ep V)
    (healAfterReset : ∀ (r : (epbsSystem ep V).Run) g rh a u z,
      CleanRun r → DrainedFrom r g rh a u z → HealedFrom r u z)
    (healthy : AnyRule.HealthyReadPoint ep V)
    (localRead : LocalReadPoint ep V) : HealedSafe ep V := by
  intro cap out hcap hout X g r hr ⟨hhealthy, hprogress⟩
  have prefix_of_extends := confirmed_ledger_prefix localRead
  by_cases hc : (epbsSystem ep V).Excuse r
  · exact Or.inr hc
  left
  have hv : r.2.ExecutionValid := hr
  have clean : CleanRun r := ⟨hr, hc⟩
  let heal := (epbsSystem ep V).heal (epbsContract ep) cap X g r
  have hcut : ∀ j ≤ r.2.events.length, r.2.cutTime j ≤ r.2.horizon := by
    intro j hj
    cases j with
    | zero => exact hv.horizon_nonneg
    | succ j =>
      have hj' : j < r.2.events.length := by omega
      simpa only [Run.cutTime, List.getElem?_eq_getElem hj'] using
        (hv.in_horizon _ (List.getElem_mem hj')).2
  have houtput : out = .confirmed := by
    rcases hcap with rfl | rfl <;> exact (Option.some.inj hout).symm
  subst out
  by_cases hh : heal ≤ r.2.horizon
  · have hbd := resetBound_resetHeight hr hhealthy.2.1.1
      ((resetCut_le_heal htimeout X cap).trans hh)
    obtain ⟨a, _, _, _, hdrained, _, i, B, hopen, hslot, hstart, hmargin, hbefore⟩ :=
      reset r g cap X hcap htimeout (runHealthy_of_healthy clean hhealthy) _ hbd hprogress hh
    have htime : evtTime r i = slotStart r B.slot := proposed_time hopen.1
    have hΔ := r.1.ΔAC_pos
    have hd := hdrained B.slot r.2.horizon hslot (by linarith) le_rfl
    rw [← htime] at hstart hmargin
    obtain ⟨agree, extend, _⟩ := healthy.healed r g _ a i B r.2.horizon clean hopen hd
      (healAfterReset r g _ a B.slot r.2.horizon clean hd)
      hstart hmargin
    have hstrict : ∀ t : Time, heal ≤ t → evtTime r i + 6 * r.1.ΔAC < t := by
      intro t ht
      change slotStart r B.slot + 6 * r.1.ΔAC + 2 ≤ heal at hbefore
      rw [← htime] at hbefore
      linarith
    constructor
    · intro v w j k hj hk hv' hw'
      have h := agree v w j k (hstrict _ hj.2) (hstrict _ hk.2)
        (hcut _ hj.1) (hcut _ hk.1) ⟨hj.1, hv'⟩ ⟨hk.1, hw'⟩
      exact h.imp (prefix_of_extends.prefix r clean.1 clean.2 v w j k ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩)
        (prefix_of_extends.prefix r clean.1 clean.2 w v k j ⟨hk.1, hw'.1⟩ ⟨hj.1, hv'.1⟩)
    · intro v j k hj hjk hk hv' hw'
      exact prefix_of_extends.prefix r clean.1 clean.2 v v j k ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩
        (extend v j k hjk (hstrict _ hj.2) (hcut _ hk.1) ⟨hj.1, hv'⟩ ⟨hk.1, hw'⟩)
  · constructor
    · intro v w j k hj
      exact (hh (hj.2.trans (hcut _ hj.1))).elim
    · intro v j k hj
      exact (hh (hj.2.trans (hcut _ hj.1))).elim

end Consensus.EpbsGoldilocks.Correct

end
