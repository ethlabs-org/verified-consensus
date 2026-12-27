module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeldHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt

/-! # Healthy ready-reader safety from one drained opening -/

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {rh : Nat}

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

set_option backward.isDefEq.respectTransparency false in
/-- **Ready readers are safe from the heal point of a healthy run**, for any quorum rule. -/
theorem readySafe_of_runHealthy (htimeout : 3 * ep.fgSlots ≤ ep.timeout)
    (reset : AnyRule.ResetHealBudgetSupply ep V)
    (healAfterReset : ∀ (r : (epbsSystem ep V).Run) g rh a u z,
      CleanRun r → DrainedFrom r g rh a u z → HealedFrom r u z)
    (healthy : AnyRule.HealthyReadPoint ep V)
    {r : (epbsSystem ep V).Run} {g : Time} (run : RunHealthy r g)
    {cap : Capability} (hcap : cap = .available ∨ cap = .stable) {X : ℕ+}
    (hprogress : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X
      ((epbsSystem ep V).ready (epbsContract ep) g r)
      ((epbsSystem ep V).heal (epbsContract ep) cap X g r) r) :
    ((epbsSystem ep V).trace r).ReadySafe ((epbsSystem ep V).cDur (epbsContract ep) r) .confirmed
      ((epbsSystem ep V).heal (epbsContract ep) cap X g r) := by
  have clean := run.clean
  have hv : r.2.ExecutionValid := clean.1
  let heal := (epbsSystem ep V).heal (epbsContract ep) cap X g r
  have hcut {j : Nat} (hj : j ≤ r.2.events.length) : r.2.cutTime j ≤ r.2.horizon :=
    ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon j hj
  -- the readers from the heal point on, given one of them
  have key : ∀ {v : V} {t : Time}, heal ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t →
      ∃ h, (∀ t : Time, heal ≤ t → h < t) ∧
      (∀ y w j k, h < r.2.cutTime j → h < r.2.cutTime k → r.2.cutTime j ≤ r.2.horizon →
        r.2.cutTime k ≤ r.2.horizon → ReadyCut r y j → ReadyCut r w k →
        CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k)) ∧
      ∀ y j k, j ≤ k → h < r.2.cutTime j → r.2.cutTime k ≤ r.2.horizon → ReadyCut r y j →
        ReadyCut r y k → RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k) := by
    intro v t ht hth hvt
    have hh : heal ≤ r.2.horizon := ht.trans hth
    have hbd := run.healthy.resetBound clean ((resetCut_le_heal htimeout X cap).trans ht) hvt
    obtain ⟨a, _, _, _, hdrained, _, i, B, hopen, hslot, hstart, hmargin, hbefore⟩ :=
      reset r g cap X hcap htimeout run _ hbd hprogress hh
    have htime : evtTime r i = slotStart r B.slot := proposed_time hopen.1
    have hΔ := r.1.ΔAC_pos
    have hd := hdrained B.slot r.2.horizon hslot (by linarith) le_rfl
    rw [← htime] at hstart hmargin
    obtain ⟨agree, extend, _⟩ := healthy.healed r g _ a i B r.2.horizon clean hopen hd
      (healAfterReset r g _ a B.slot r.2.horizon clean hd)
      hstart hmargin
    refine ⟨evtTime r i + 6 * r.1.ΔAC, fun t ht => ?_, agree, extend⟩
    change slotStart r B.slot + 6 * r.1.ΔAC + 2 ≤ heal at hbefore
    rw [← htime] at hbefore
    linarith
  constructor
  · intro v w j k hj hk hv' hw'
    obtain ⟨_, hstrict, agree, -⟩ := key hj.2 (hcut hj.1) hv'.1
    have h := agree v w j k (hstrict _ hj.2) (hstrict _ hk.2)
      (hcut hj.1) (hcut hk.1) ⟨hj.1, hv'⟩ ⟨hk.1, hw'⟩
    exact h.imp (confirmed_prefix_of_runExtends clean ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩)
      (confirmed_prefix_of_runExtends clean ⟨hk.1, hw'.1⟩ ⟨hj.1, hv'.1⟩)
  · intro v j k hj hjk hk hv' hw'
    obtain ⟨_, hstrict, -, extend⟩ := key hj.2 (hcut hj.1) hv'.1
    exact confirmed_prefix_of_runExtends clean ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩
      (extend v j k hjk (hstrict _ hj.2) (hcut hk.1) ⟨hj.1, hv'⟩ ⟨hk.1, hw'⟩)

/-- **Healed safety at the stock rule** (`healedSafe`). -/
theorem healedSafe_of [ep.Stock] (htimeout : 3 * ep.fgSlots ≤ ep.timeout)
    (reset : AnyRule.ResetHealBudgetSupply ep V)
    (healAfterReset : ∀ (r : (epbsSystem ep V).Run) g rh a u z,
      CleanRun r → DrainedFrom r g rh a u z → HealedFrom r u z)
    (healthy : AnyRule.HealthyReadPoint ep V) :
    HealedSafe ep V := by
  intro cap out hcap hout X g r hv ⟨hs, hp⟩
  obtain rfl : out = .confirmed := by
    rcases hcap with rfl | rfl <;> exact (Option.some.inj hout).symm
  by_cases hc : (epbsSystem ep V).Excuse r
  · exact Or.inr hc
  · exact Or.inl (readySafe_of_runHealthy htimeout reset healAfterReset healthy
      (runHealthy_of_healthy ⟨hv, hc⟩ hs) hcap hp)

end Consensus.EpbsGoldilocks.Correct

end
