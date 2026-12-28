module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Continuation
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Convicted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudgetCount
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.SysLog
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import Mathlib.Tactic.NormNum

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
    (h : Handover (epbsAdvert ep) rho g T) (h0 : 0 ≤ T) (hT : T ≤ rho.horizon) :
    RunHealthy (cutAt (ep := ep) ⟨E, rho⟩ T) g := by
  have hclean := cutAt_clean (r := (⟨E, rho⟩ : (epbsSystem ep V).Run)) ⟨hv, hc⟩ h0 hT
  have hh := (healthy_iff (F := epbsFamily ep) (K := epbsAdvert ep)
    (rho.upTo T) g).2 (h.healthy_upTo hv hT)
  exact ⟨hclean, hh.1, healthy_quorumFacts hclean hh, hh.2.1.2, hh.2.2.1, hh.2.2.2⟩

/-- The slot at which a run is drained starts at least four delays after the ready point. -/
private theorem ready_before_drained {r : (epbsSystem ep V).Run} {g a : Time} {s : Nat}
    (hcr : resetCut r g < a) (hd : drainTime ep r a ≤ s) :
    max g 0 + (epbsSystem ep V).cDur (epbsContract ep) r + 1 + 4 * r.1.ΔAC ≤ slotStart r s := by
  have hΔ := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have hmod := Int.emod_lt_of_pos a hL
  have hdiv := Int.emod_add_mul_ediv a (4 * r.1.ΔAC)
  have hgr := (resetCut_bounds (r := r) g).1
  have hq : 0 ≤ a / (4 * r.1.ΔAC) :=
    Int.ediv_nonneg ((le_max_right g 0).trans (hgr.trans hcr.le)) hL.le
  have hdB' : slotStart r (drainTime ep r a) ≤ slotStart r s := slotStart_le hd
  have hdt : slotStart r (drainTime ep r a) =
      4 * r.1.ΔAC * (a / (4 * r.1.ΔAC) + 2 * ep.k + 5) := by
    change 4 * r.1.ΔAC * (((a / (4 * r.1.ΔAC)).toNat + 2 * ep.k + 5 : Nat) : Time) = _
    push_cast
    rw [Int.toNat_of_nonneg hq]
  have hk := mul_nonneg (Int.natCast_nonneg ep.k) hΔ.le
  have h2 : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
  have hk2 := mul_le_mul_of_nonneg_right h2 hΔ.le
  have h1 : (1 : Time) ≤ r.1.ΔAC := hΔ
  have hcd := cDur_le (r := r)
  nlinarith

/-- **A healthy run is sleepy from an honest proposal** whose slot closes before the heal point, for
any quorum rule. `v` is a validator honest at a time after the heal point. -/
theorem exists_start_of_healthy (reset : AnyRule.ResetHealBudgetSupply ep V)
    (ht : 3 * ep.fgSlots ≤ ep.timeout) {r : (epbsSystem ep V).Run} {g : Time}
    (run : RunHealthy r g) {cap : Capability} (hcap : cap = .available ∨ cap = .stable) {X : ℕ+}
    {v : V} {t : Time} (hvt : r.2.point.HonestAt v t)
    (hheal : (epbsSystem ep V).heal (epbsContract ep) cap X g r ≤ t) (hth : t ≤ r.2.horizon)
    (hprog : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X
      ((epbsSystem ep V).ready (epbsContract ep) g r)
      ((epbsSystem ep V).heal (epbsContract ep) cap X g r) r) :
    ∃ s : Start, slotStart r s.slot + 6 * r.1.ΔAC + 2 ≤
        (epbsSystem ep V).heal (epbsContract ep) cap X g r ∧
      SleepyFrom r s ∧ ACService r s.gst r.2.horizon := by
  have hclean := run.clean
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hbd := run.healthy.resetBound hclean ((resetCut_le_heal ht X cap).trans hheal) hvt
  obtain ⟨a, hreset, -, -, hdr, -, i, B, hB, hdB, hm, hBh, hBheal⟩ :=
    reset r g cap X hcap ht run _ hbd hprog (hheal.trans hth)
  have hD := hdr B.slot r.2.horizon hdB (by linarith) le_rfl
  have hagree (y z : V) (i j : Nat) (hy : HonestCut r y i) (hz : HonestCut r z j) :
      (Reads.atCut r y i).node.fg.CertsAgreeWith (Reads.atCut r z j).node.fg := by
    have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
    have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have store {w : V} {n : Nat} (hw : HonestCut r w n) :
        HonestStore r r.2.horizon (hn := hn) (Reads.atCut r w n).node.fg :=
      honestStore_atCut hw.1 (hl.cutTime_mono 0 n (Nat.zero_le n) hw.1)
        (hl.cutTime_le_horizon n hw.1)
        (fun k hk => hl.cutTime_mono (k + 1) n (Nat.succ_le_of_lt hk) hw.1) hw.2
    exact (store hy).agree (run.healthy.quorum hn).agree (store hz)
  have hready := ready_before_drained hreset.cut_lt hdB
  refine ⟨_, hBheal, ⟨hclean, faultyShort_iff.2 fun hn => (run.healthy.quorum hn).faulty,
    startsAt_of_drained hclean hagree hB hD hm hBh, ?_⟩, acService_of_psync hv hclean.2
      ((sysOf_delivers_iff (F := epbsFamily ep) r.2 _ _).1 run.healthy.sync)⟩
  refine EnvPoint.committeeSleepyOn_of_awake (by change (1 / 2 : ℚ) ≤ 1 / 2; norm_num)
    (mul_nonneg (Int.natCast_nonneg _) hΔ.le) le_rfl fun t h1 h2 hne => ⟨fun v u hu hut hf =>
      run.healthy.awake v u ?_ (hut.trans h2) hf, ?_⟩
  · change 4 * r.1.ΔAC * (B.slot : Int) ≤ t at h1
    change max 0 (t - (epbsSystem ep V).cDur (epbsContract ep) r - 1) ≤ u at hu
    change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) at hready
    linarith [le_max_right 0 (t - (epbsSystem ep V).cDur (epbsContract ep) r - 1)]
  · change 4 * r.1.ΔAC * (B.slot : Int) ≤ t at h1
    change _ ≤ 4 * r.1.ΔAC * (B.slot : Int) at hready
    have h := run.healthy.committee t (by linarith [twelve_le_cDur (r := r)]) h2 hne
    change _ < (1 / 2 : ℚ) * _ at h
    have hle := Finset.card_le_card (Finset.inter_subset_inter_right
      (u := (epbsProgress ep V).toExternal.selected ((epbsSystem ep V).pt r).env
        ((epbsProgress ep V).toExternal.ext r) t)
      (r.2.point.faultyAt_mono (min_le_right (t + (epbsSystem ep V).committeeAheadDur
        (epbsContract ep) r) r.2.horizon)))
    have hle' := (Nat.cast_le (α := ℚ)).2 hle
    have key (a b : ℚ) (hab : a < 1 / 2 * b) : 2 * a < b := by linarith
    refine (Nat.cast_lt (α := ℚ)).1 ?_
    push_cast
    exact (mul_le_mul_of_nonneg_left hle' (by norm_num)).trans_lt (key _ _ h)

/-- **A run that hands over at or after its heal point is sleepy from an honest proposal**, whose
slot closes before the heal point. The slot before the proposal's already has a sleepy committee. -/
theorem exists_start [ep.Stock] (reset : AnyRule.ResetHealBudgetSupply ep V)
    (ht : 3 * ep.fgSlots ≤ ep.timeout) (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    {g T : Time} (h : Handover (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon)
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
  have hready : readyFrom (epbsAdvert ep) rho g + 4 * r.1.ΔAC ≤ slotStart r B.slot :=
    ready_before_drained (r := r') hreset.cut_lt hdB
  have hcom := h.committeeSleepyOn_from_ready (by change (1 / 2 : ℚ) ≤ 1 / 2; norm_num)
    (by change 5 ≤ 6; decide)
  refine ⟨i, B, _, honestProposal_of_cut hclean.1 hB, rfl, rfl, hm,
    fun t ht' => hcom t (by linarith), hBheal, ⟨hclean, ?_, hstart, fun t ht' => hcom t ?_⟩, ?_⟩
  · exact faultyShort_iff.2 fun hn => sleepy_faultyFail hclean h.sleepy hT hn
  · change slotStart r B.slot ≤ t at ht'
    linarith
  · exact acService_of_psync hclean.1 hclean.2 h.sync

end Consensus.EpbsGoldilocks

end
