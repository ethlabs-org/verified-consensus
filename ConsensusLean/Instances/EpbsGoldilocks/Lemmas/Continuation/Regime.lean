module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Continuation
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Convicted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudgetCount
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeldHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SleepyService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A run that hands over starts at an honest proposal

`exists_start`: a run that hands over at `T`, at or after the heal point, is sleepy from the opening
of its healed part (`SleepyFrom`): an honest proposal `B` whose slot closes before the heal point.
The facts about the time before `B` come from the run cut short at `T`, which is healthy. -/

public section

namespace Consensus.EpbsGoldilocks

open Model Goldilocks FGProjection.RunCuts Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {rho : Model.Run (epbsFamily ep) E}

/-- The cut run of a hand-over is healthy. -/
theorem runHealthy_cut [ep.Stock] (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (h0 : 0 ≤ T) (hT : T ≤ rho.horizon) :
    RunHealthy (cutAt (ep := ep) ⟨E, rho⟩ T) g := by
  have hclean := cutAt_clean (r := (⟨E, rho⟩ : (epbsSystem ep V).Run)) ⟨hv, hc⟩ h0 hT
  have hh := (healthy_iff (F := epbsFamily ep) (K := epbsAdvert ep) epbsLeaders_observes
    (rho.upTo T) g).2 (h.healthy_upTo epbsLeaders_observes hv hT)
  exact ⟨hclean, hh.1, healthy_quorumFacts hclean hh, hh.2.1.2, hh.2.2.1, hh.2.2.2⟩

/-- **A run that hands over at or after its heal point is sleepy from an honest proposal**, whose
slot closes before the heal point. The slot before the proposal's already has a sleepy committee. -/
theorem exists_start [ep.Stock] (reset : AnyRule.ResetHealBudgetSupply ep V)
    (ht : 3 * ep.fgSlots ≤ ep.timeout) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    {g T : Time} (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon)
    {cap : Capability} (hcap : cap ≠ .final) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho cap X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
      (healFrom (epbsAdvert ep) rho cap X g)) :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    ∃ i B s, HonestProposal r i B ∧ s.slot = B.slot ∧ s.node = ⟨B.root, .pending⟩ ∧
      s.gst + 4 * r.1.ΔAC ≤ slotStart r B.slot ∧
      CommitteeSleepyFrom r (slotStart r B.slot - 4 * r.1.ΔAC) ∧
      slotStart r B.slot + 6 * r.1.ΔAC + 2 ≤ healFrom (epbsAdvert ep) rho cap X g ∧
      SleepyFrom r s ∧ ACService r s.gst r.2.horizon := by
  intro r
  have hclean : CleanRun r := ⟨hv, hc⟩
  have hΔ := r.1.ΔAC_pos
  have hheal0 : 0 ≤ healFrom (epbsAdvert ep) rho cap X g :=
    add_nonneg (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg _) hΔ.le)
  have h0 : 0 ≤ T := hheal0.trans hheal
  have hcap' : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
  let r' := cutAt r T
  have run : RunHealthy r' g := runHealthy_cut hv hc h h0 hT
  -- some validator is honest at the horizon
  obtain ⟨v, hvh⟩ : ∃ v, r.2.point.HonestAt v r.2.horizon := by
    by_contra! hall
    have hhalf := FGBudget.sleepy_faultCount_half (r := r) h.sleepy hT
    have huniv : r.2.point.faultyAt r.2.horizon = Finset.univ :=
      Finset.eq_univ_of_forall fun v => not_not.1 (hall v)
    change 2 * (r.2.point.faultyAt r.2.horizon).card < _ at hhalf
    rw [huniv, Finset.card_univ] at hhalf
    omega
  have hcut : resetCut r' g ≤ T := (resetCut_le_heal ht X cap).trans hheal
  have hbd := run.healthy.resetBound run.clean (v := v) hcut
    (fun hf => hvh (r.2.faultyAt_mono hT hf))
  have hprog : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X
      ((epbsSystem ep V).ready (epbsContract ep) g r')
      ((epbsSystem ep V).heal (epbsContract ep) cap X g r') r' := by
    have hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X
        ((epbsSystem ep V).ready (epbsContract ep) g r)
        ((epbsSystem ep V).heal (epbsContract ep) cap X g r) r := by
      rw [epbsLeaders_progress]
      exact hled
    unfold System.prog at hp ⊢
    exact (epbsProgress ep V).shrink (p := r.2.point) hT hp
  obtain ⟨a, hreset, -, -, hdr, -, i, B, hB, hdB, hm, -, hBheal⟩ :=
    reset r' g cap X hcap' ht run _ hbd hprog hheal
  have hBT : slotStart r B.slot + 6 * r.1.ΔAC ≤ T := by
    change slotStart r B.slot + 6 * r.1.ΔAC + 2 ≤ healFrom (epbsAdvert ep) rho cap X g at hBheal
    linarith
  have hD := hdr B.slot T hdB (by change slotStart r B.slot ≤ T; linarith) le_rfl
  have hstart := startsAt_of_cut hclean
    (fun y z i j hy hz => certsAgreeWith_of_convictedBelow (r := r) h.convicted hy hz)
    h0 hT hB hD hm hBT
  have hready : readyFrom (epbsAdvert ep) rho g + 4 * r.1.ΔAC ≤ slotStart r B.slot := by
    have hcr := hbd.cut_lt_reset hreset
    have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
    have hmod := Int.emod_lt_of_pos a hL
    have hdiv := Int.emod_add_mul_ediv a (4 * r.1.ΔAC)
    have hgr := (resetCut_bounds (r := r') g).1
    have hq : 0 ≤ a / (4 * r.1.ΔAC) :=
      Int.ediv_nonneg ((le_max_right g 0).trans (hgr.trans hcr.le)) hL.le
    have hdB' : slotStart r (drainTime ep r' a) ≤ slotStart r B.slot := slotStart_le hdB
    have hdt : slotStart r (drainTime ep r' a) =
        4 * r.1.ΔAC * (a / (4 * r.1.ΔAC) + 2 * ep.k + 5) := by
      change 4 * r.1.ΔAC * (((a / (4 * r.1.ΔAC)).toNat + 2 * ep.k + 5 : Nat) : Time) = _
      push_cast
      rw [Int.toNat_of_nonneg hq]
    have hk := mul_nonneg (Int.natCast_nonneg ep.k) hΔ.le
    have h2 : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    have hk2 := mul_le_mul_of_nonneg_right h2 hΔ.le
    change max g 0 + 19 * r.1.ΔAC + 1 + 4 * r.1.ΔAC ≤ _
    have h1 : (1 : Time) ≤ r.1.ΔAC := hΔ
    change max g 0 ≤ resetCut r' g at hgr
    nlinarith
  have hcom := h.committeeSleepyOn_from_ready (by change (1 / 2 : ℚ) ≤ 1 / 2; norm_num)
    (by change 5 ≤ 6; decide)
  refine ⟨i, B, _, honestProposal_of_cut hclean.1 hB, rfl, rfl, hm,
    fun t ht' => hcom t (by linarith), hBheal, ⟨hclean, ?_, hstart, ?_, fun t ht' => hcom t ?_⟩, ?_⟩
  · exact faultyShort_iff.2 fun hn => sleepy_faultyFail hclean h.sleepy hT hn
  · exact fun t ht' => h.sleepyOn_from_ready hT (by change (1 / 2 : ℚ) ≤ 1; norm_num) t
      (by change slotStart r B.slot ≤ t at ht'; linarith)
  · change slotStart r B.slot ≤ t at ht'
    linarith
  · exact acService_of_psync hclean.1 hclean.2 h.sync

/-- **Confirmations stay compatible across the hand-over**: on a run that hands over, any two nodes
confirmed by honest validators from the opening on are compatible, before and after the
hand-over. -/
theorem exists_start_eventSafety [ep.Stock] (reset : AnyRule.ResetHealBudgetSupply ep V)
    (ht : 3 * ep.fgSlots ≤ ep.timeout) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    {g T : Time} (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon)
    {cap : Capability} (hcap : cap ≠ .final) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho cap X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
      (healFrom (epbsAdvert ep) rho cap X g)) :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    ∃ s : Start, slotStart r s.slot + 6 * r.1.ΔAC + 2 ≤ healFrom (epbsAdvert ep) rho cap X g ∧
      ∀ i x y, EventFrom r s i x → EventFrom r s i y → CompatibleNodes r x y := by
  intro r
  have hclean : CleanRun r := ⟨hv, hc⟩
  obtain ⟨i, B, s, hB, hs, -, -, -, hheal', hsl, hsvc⟩ :=
    exists_start reset ht hv hc h hT hcap hheal hled
  have hne : (HonestBlocks r).Nonempty :=
    ⟨B, honestProposal_mem_honestBlocks (r := r) hclean.1 hclean.2 hB (proposed_slot_pos hB.1)⟩
  exact ⟨s, hs ▸ hheal', sleepy_eventSafety hsl hsvc hne⟩

end Consensus.EpbsGoldilocks

end
