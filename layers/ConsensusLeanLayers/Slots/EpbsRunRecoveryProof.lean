module
public import ConsensusLeanLayers.Slots.EpbsRunRecovery
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLeanLayers.Check.EpbsRecovery
import ConsensusLeanLayers.Check.QuickHeld
import ConsensusLeanLayers.Slots.EpbsBlocks
import ConsensusLeanLayers.Slots.EpbsEngine
import ConsensusLeanLayers.Slots.EpbsHeard
import ConsensusLeanLayers.Slots.EpbsKeepLocks
import ConsensusLeanLayers.Slots.EpbsLockSign
import ConsensusLeanLayers.Slots.EpbsPath
import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsSigns
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLeanLayers.Slots.TodayRenewalProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeldHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Round
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowHeldCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Regime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # A healthy run of today's ePBS engine recovers: the proof

* **Few offend** (`fewOffend`). What offends in the text is slashable, and an honest validator never
  releases two votes like that.
* **The run is renewed** (`engineRenews`). The library gives the first signature above the old
  heights and its time (`exists_reset_of_rise`). The healthy time is put at slot `s₀ - 2`, so that
  "old" reaches the end of slot `s₀`. The leaders are those of the original healthy time: the heal
  point leaves room for the delay. The signer holds a lock on a place that high (`sign_reads`,
  `locks_sign`). If this is an early confirmation of the slot that has just begun, the lock is still
  there after the count (`Setting.write_held`).

`TodayEpbsQuick.recovers` does the rest (`engineRecovers`). That the slots are good is
`engineHealthyGood`. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Model Blocks TodayEpbs Optimistic Chain

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-! ## Few offend -/

omit [Nonempty V] in
/-- Two slashable votes for finality conflict. -/
private theorem conflicts_of {x x' : (Model.protoOf (epbsFamily ep) r.1).Object} {y y' : Goldilocks.FG.Att (Model.pubOf r.1).n} (hx : x.msg = .data (.fg y)) (hx' : x'.msg = .data (.fg y')) (hs : Goldilocks.FG.slashable y y') :
    (Model.protoOf (epbsFamily ep) r.1).conflicts x x' = true := by
  obtain ⟨a, m, cs⟩ := x
  obtain ⟨a', m', cs'⟩ := x'
  obtain rfl : m = _ := hx
  obtain rfl : m' = _ := hx'
  exact decide_eq_true hs

/-- **An honest validator does not offend.** -/
theorem offends_faulty (hc : Clean r) {v : V} (h : (record r).Offends v) : v ∈ r.2.faultyAt r.2.horizon := by
  by_contra hh
  obtain ⟨b, b', e, T, T', hne, ⟨p, ⟨y, ⟨-, B, -, ⟨hB, -⟩, hy⟩, p₁, hp, rfl⟩, h1⟩, ⟨p', ⟨y', ⟨-, B', -, ⟨hB', -⟩, hy'⟩, rfl⟩, h2⟩⟩ := h
  obtain ⟨h1, h1'⟩ := Prod.mk.inj h1
  obtain rfl : r.2.key y.val = v := h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
  have hT := (Prod.mk.inj (Prod.mk.inj h2).2).2
  subst hT
  have h2' : r.2.key y'.val = r.2.key y.val := (Prod.mk.inj h2).1
  have h3 : y'.h = p₁.1 := (Prod.mk.inj (Prod.mk.inj h2).2).1
  have rel : ∀ {A : Beacon (Fintype.card V)} {a : Goldilocks.FG.Att (Fintype.card V)}, A ∈ HonestBlocks r → a ∈ A.fgPayload → r.2.key a.val ∉ r.2.faultyAt r.2.horizon → ∃ j, ∃ x ∈ r.2.releasesAt j, x.msg = .data (.fg a) := by
    rintro A a ⟨w, i, t, hi, -, -, -, hA⟩ ha hu
    obtain ⟨-, -, -, -, -, -, l, -, -, x, -, hx, hm⟩ := att_from hc.exec hi hA ha hu
    exact ⟨l, x, hx, hm⟩
  obtain ⟨j, x, hx, hm⟩ := rel hB hy hh
  obtain ⟨j', x', hx', hm'⟩ := rel hB' hy' (by rw [h2']; exact hh)
  have hs : Goldilocks.FG.slashable y y' := ⟨(r.2.key.injective h2').symm, .inl ⟨p₁, by rw [hp]; exact List.mem_singleton_self _, h3, fun e => hne (by rw [← e])⟩⟩
  exact Correct.releases_not_conflict r.2 hc.exec hx hx' (conflicts_of hm hm' hs)

/-- **Few validators offend in a healthy run.** -/
theorem fewOffend : FewOffend r := by
  intro gst hc h
  have hf : 3 * (r.2.faultyAt r.2.horizon).card < Fintype.card V := by
    have h1 : ((r.2.faultyAt r.2.horizon).card : ℚ) < 1 / 3 * (Fintype.card V : ℚ) := h.2.1.1
    have h2 : 3 * ((r.2.faultyAt r.2.horizon).card : ℚ) < Fintype.card V := by linarith
    exact_mod_cast h2
  rw [Nat.card_eq_fintype_card]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 3 ?_) hf
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard fun v hv => offends_faulty hc hv

/-! ## Old heights -/

omit [Nonempty V] in
/-- **No store has a chain above the held height until the cut**, also at a node that turned faulty before: it got all that it has while it was honest. -/
private theorem held_old (hv : (epbsSystem ep V).Valid r) {g : Time} (hz : ∃ z, r.2.point.HonestAt z (resetCut r g)) (v : V) :
    ∀ i ≤ r.2.events.length, (∀ k < i, evtTime r k ≤ resetCut r g) → (Reads.atCut r v i).node.fg.hmax ≤ heldHeight r g := by
  intro i
  induction i with
  | zero =>
    intro _ _
    obtain ⟨z, hz⟩ := hz
    exact hmax_le_heldHeight (y := z) (i := 0) resetCut_nonneg le_rfl (Nat.zero_le _) hz
  | succ i ih =>
    intro hi ht
    have hil : i < r.2.events.length := hi
    by_cases hy : ∃ ev, r.2.events[i]? = some ev ∧ ev.node = v
    · obtain ⟨ev, he, hy⟩ := hy
      refine hmax_le_heldHeight (Family.cutTime_succ_mem hv hil).1 (ht i (Nat.lt_succ_self i)) (Nat.le_findGreatest hil le_rfl) ?_
      rw [show r.2.cutTime (i + 1) = ev.time from evtTime_of_getElem he, ← hy]
      exact (show r.2.ExecutionValid from hv).honest_only ev (List.mem_of_getElem? he)
    · rw [(event_other (r := r) (y := v) (i := i) fun ev he h => hy ⟨ev, he, h⟩).2]
      exact ih hil.le fun k hk => ht k (hk.trans (Nat.lt_succ_self i))

/-! ## The renewal -/

omit [Nonempty V] in
private theorem slotStart_time (s : Nat) : slotStart r s = time r (4 * s) := by
  unfold slotStart time
  push_cast
  ring

omit [Nonempty V] in
private theorem time_add (m n : Nat) : time r (m + n) = time r m + (n : Time) * r.1.ΔAC := by
  unfold time
  push_cast
  ring

omit [Nonempty V] in
/-- **Slots up to the bound, and `X` more, are over by the heal point.** -/
theorem by_heal {X : ℕ+} {gst : Time} {s₀ n : Nat} (h : LedRun r X gst s₀) (hn : n ≤ 40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 52) :
    time r (4 * s₀ + n) ≤ healFrom (epbsAdvert ep) r.2 .available X gst := by
  have hΔ := r.1.ΔAC_pos
  have h1 : time r (4 * s₀) < max gst 0 + 19 * r.1.ΔAC + 1 + 4 * r.1.ΔAC := h.first
  have h2 : healFrom (epbsAdvert ep) r.2 .available X gst = max gst 0 + ((40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75 : Nat) : Time) * r.1.ΔAC := rfl
  have h3 : ((23 + n : Nat) : Time) * r.1.ΔAC ≤ ((40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75 : Nat) : Time) * r.1.ΔAC :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (by omega)) hΔ.le
  rw [h2, time_add]
  push_cast at h3 ⊢
  linarith [Int.lt_add_one_iff.1 (show time r (4 * s₀) < max gst 0 + 23 * r.1.ΔAC + 1 by linarith)]

omit [Nonempty V] in
/-- A healthy run in the words of the library. -/
theorem run_healthy (hc : Clean r) {g : Time} (h : Healthy (epbsAdvert ep) r.2 g) : RunHealthy r g := by
  have : ep.Stock := ⟨hc.quorum⟩
  refine runHealthy_of_healthy ⟨hc.exec, hc.digests⟩ ⟨(sysOf_delivers_iff r.2 _ _).2 h.1, h.2.1, (sysOf_slowWithin_iff r.2 _ _).2 h.2.2.1, ?_⟩
  have com := h.2.2.2
  rw [← selected_eq r.2] at com
  exact com

omit [Nonempty V] in
/-- **The first signature above the old heights comes in time.** -/
private theorem first_sign (hc : Clean r) {X : ℕ+} {gst : Time} {s₀ : Nat} (h : LedRun r X gst s₀) (hn : (honest r).Nonempty) :
    ∃ H, (∀ v i, i ≤ r.2.events.length → (∀ k < i, evtTime r k ≤ time r (4 * s₀ + 4)) → (Reads.atCut r v i).node.fg.hmax ≤ H) ∧
      ∃ y k att, SignAt r y k att ∧ att.h = H + 1 ∧ evtTime r k ≤ time r (4 * s₀ + (32 * ep.k + 40 * X + 24 * ep.timeout + 51)) + 1 := by
  have : ep.Stock := ⟨hc.quorum⟩
  have hv := hc.exec
  have clean : CleanRun r := ⟨hv, hc.digests⟩
  have hΔ : 1 ≤ r.1.ΔAC := r.1.ΔAC_pos
  have hk := ep.two_le_k
  obtain ⟨z, hz⟩ := hn
  have hready : readyFrom (epbsAdvert ep) r.2 gst = max gst 0 + 19 * r.1.ΔAC + 1 := rfl
  have hr := h.ready
  have hr' := h.first
  rw [hready] at hr hr'
  have h0 : 0 ≤ max gst 0 := le_max_right _ _
  obtain ⟨m, rfl⟩ : ∃ m, s₀ = m + 2 := by
    refine ⟨s₀ - 2, (Nat.sub_add_cancel ?_).symm⟩
    by_contra hlt
    have : time r (4 * s₀) ≤ time r 4 := by
      unfold time
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (by omega)) (by linarith)
    have e : time r 4 = 4 * r.1.ΔAC := rfl
    linarith
  have em : time r (4 * (m + 2)) = slotStart r m + 8 * r.1.ΔAC := by
    rw [slotStart_time]
    exact time_add (4 * m) 8
  have hg0 : 0 ≤ slotStart r m := by unfold slotStart; positivity
  have hg : gst ≤ slotStart r m := by linarith [le_max_left gst 0]
  -- the run is healthy from slot `m` on too
  have h' : Healthy (epbsAdvert ep) r.2 (slotStart r m) := healthy_later hg h.healthy
  have run := run_healthy hc h'
  have hcut : resetCut r (slotStart r m) = time r (4 * (m + 2) + 4) := by
    unfold resetCut
    rw [max_eq_left hg0]
    have : slotStart r m / (4 * r.1.ΔAC) = m := by
      unfold slotStart
      exact Int.mul_ediv_cancel_left _ (by linarith)
    rw [this, Int.toNat_natCast]
    unfold time
    push_cast
    ring
  -- the bound is before the heal point
  have hR : (resetCoeff ep X : Time) = 16 * (ep.k : Time) + 32 * (X : Nat) + 16 * (ep.timeout : Time) + 48 := by
    unfold resetCoeff
    push_cast
    ring
  have hB : (epbsSystem ep V).ready (epbsContract ep) (slotStart r m) r + ((resetCoeff ep X : Time) + 4 * ep.k) * r.1.ΔAC ≤ time r (4 * (m + 2) + (32 * ep.k + 40 * X + 24 * ep.timeout + 51)) + 1 := by
    change max (slotStart r m) 0 + 19 * r.1.ΔAC + 1 + _ ≤ _
    rw [max_eq_left hg0, hR, time_add, em]
    push_cast
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast hk
    have : 0 ≤ (12 * (ep.k : Time) + 8 * (X : Nat) + 8 * (ep.timeout : Time) - 8) * r.1.ΔAC := mul_nonneg (by linarith [Int.natCast_nonneg (X : Nat), Int.natCast_nonneg ep.timeout]) (by linarith)
    linarith
  have hBh : time r (4 * (m + 2) + (32 * ep.k + 40 * X + 24 * ep.timeout + 51)) + 1 ≤ healFrom (epbsAdvert ep) r.2 .available X gst := by
    refine le_trans ?_ (by_heal h (n := 32 * ep.k + 40 * X + 24 * ep.timeout + 52) (by omega))
    rw [time_add, time_add]
    push_cast
    linarith
  have hch : resetCut r (slotStart r m) ≤ r.2.horizon := by
    rw [hcut]
    exact (by_heal h (n := 4) (by omega)).trans h.reached
  have hzc : r.2.point.HonestAt z (resetCut r (slotStart r m)) := fun hf => hz (r.2.faultyAt_mono hch hf)
  obtain ⟨a, hra, -, hle⟩ := exists_reset_of_rise (ep := ep) (V := V)
    (acHealing_report_follow_of_window_warm (fun r hn clean => FGProjection.RunCuts.fgLocalRun r hn clean.1 clean.2) (fun _ _ _ _ _ _ _ _ => windowFastCarry_of_window_warm))
    (healthyService_of_regime regimeService_of_valid) (r := r) (cap := .available) (X := X) (.inl rfl) h.timeout run
    (run.healthy.resetBound clean le_rfl hzc) (ready := readyFrom (epbsAdvert ep) r.2 gst) (stop := healFrom (epbsAdvert ep) r.2 .available X gst)
    (by
      rw [show epbsProgress ep V = (epbsLeaders ep).progress V from Model.Leaders.progress_eq fun π _ _ _ _ _ => by cases π <;> rfl]
      exact h.led)
    (by
      change max gst 0 + 19 * r.1.ΔAC + 1 ≤ max (slotStart r m) 0 + 19 * r.1.ΔAC + 1
      have := max_le_max_right 0 hg
      linarith)
    (hB.trans hBh) (hB.trans (hBh.trans h.reached))
  obtain ⟨y, k, att, -, hs, hh, hka⟩ := hra.signed
  refine ⟨heldHeight r (slotStart r m), fun v i hi ht => held_old hv ⟨z, hzc⟩ v i hi (by rw [hcut]; exact ht), y, k, att, hs, hh, ?_⟩
  rw [hka]
  exact hle.trans hB

/-- **The run is renewed in time.** -/
theorem renews {X : ℕ+} {gst : Time} {s₀ : Nat} (hc : Clean r) (h : LedRun r X gst s₀) : ∃ _ : Ordered r,
    TodayEpbsQuick.Runs ep.k ep.c (committee r (catchUp r) (lookAhead r) 0) slot Slots.Name.root (heardRun r (catchUp r) (lookAhead r) 0) (mail r) (record r) justified (knows r) (honest r) (quick r) ∧
    (∀ s, (committee r (catchUp r) (lookAhead r) 0 s).Nonempty) ∧ (∀ s ≥ s₀, 2 * ((heardRun r (catchUp r) (lookAhead r) 0).others s).ncard < (committee r (catchUp r) (lookAhead r) 0 s).ncard) ∧
    (∀ s ≥ s₀, time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (catchUp r) (lookAhead r) 0 s) ∧
    ∃ H a, InTime r X gst s₀ a ∧ _root_.Consensus.Layers.Today.Renewed (record r) (parts r (catchUp r) (lookAhead r) 0) (heardRun r (catchUp r) (lookAhead r) 0) s₀ H a (o := outcome r (catchUp r) (lookAhead r) 0) := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  obtain ⟨hh, _, few, fine⟩ := (engineHealthyGood (r := r)) gst hc h.healthy
  have ho : (honest r).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.compl_empty, Set.ncard_univ] at hh
    omega
  obtain ⟨_, R, -⟩ := heardRuns (engineRuns r) (catchUp r) (lookAhead r) 0 hc (by
    change 4 * r.1.ΔAC ≤ ((5 : Nat) : Time) * r.1.ΔAC
    push_cast
    linarith) (.inl le_rfl) (by omega)
  have ready : max gst 0 + 19 * r.1.ΔAC + 1 ≤ time r (4 * s₀) := h.ready
  have mono : ∀ {a b : Nat}, a ≤ b → time r a ≤ time r b := fun h => Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h) hΔ.le
  have from' : ∀ {n}, 4 * s₀ ≤ n → max gst 0 ≤ time r n := fun hn => by linarith [mono hn]
  have few' := fun s (hs : s ≥ s₀) => few s (from' (by omega))
  have fine' := fun s (hs : s ≥ s₀) => fine s (h.ready.trans (mono (by omega)))
  have some' : ∀ s, (committee r (catchUp r) (lookAhead r) 0 s).Nonempty := fun s => Set.nonempty_of_ncard_ne_zero (by
    rw [committee_card hv]
    have : 2 ≤ (params r).committeeSize := hc.many
    omega)
  obtain ⟨H, hold, y, k, att, hs, hatt, hka⟩ := first_sign hc h ho
  -- no node has a chain above height `H`
  have old : ∀ v, ∀ b ∈ (heardRun r (catchUp r) (lookAhead r) 0).has v (4 * s₀ + 2), (record r).height b ≤ H := by
    rintro v b ⟨A, hA, eA, -⟩
    obtain ⟨i, hi⟩ := within_at hc v (4 * s₀ + 2)
    obtain ⟨t, g, -⟩ := good_cut hc ho v i
    have hA' := hi.tree hA
    have e : (⟨A.root⟩ : Name r) = b.block := Slots.Name.ext eA
    change (reading r).record.height b.block ≤ H
    rw [← e, g.isStore.height (sound hc) hA']
    exact ((Goldilocks.Store.cache_invariants _ _ _ _ (reachable_atCut v i)).2.2.2.2.1 A hA').trans (hold v i hi.len fun k hk => (hi.time k hk).trans (mono (by omega)))
  -- nobody honest sleeps
  have stayed : ∀ s, ∀ v ∈ (heardRun r (catchUp r) (lookAhead r) 0).up s 4, ∀ i, s₀ ≤ i → i < s → v ∈ (heardRun r (catchUp r) (lookAhead r) 0).up i 5 := by
    rintro s v (⟨⟨h1, -⟩, h2⟩ | ⟨h1, -⟩) i hi his
    swap; · cases h1
    have h5 : time r (4 * i + 5) ≤ time r (4 * s + 4) := mono (by omega)
    refine .inl ⟨⟨fun hf => h1 (r.2.point.faultyAt_mono h5 hf), fun u a b => ?_⟩, h5.trans h2⟩
    have b : u ≤ time r (4 * s + 4) := le_trans b h5
    exact h.healthy.2.1.2 v u ((from' (by omega : 4 * s₀ ≤ 4 * i + 0)).trans a) (b.trans h2) fun hf => h1 (r.2.point.faultyAt_mono b hf)
  have S : Setting ep.k ep.c s₀ H (committee r (catchUp r) (lookAhead r) 0) (TodayEpbsQuick.way slot Slots.Name.root (record r) (knows r) (heardRun r (catchUp r) (lookAhead r) 0) (mail r))
      (TodayEpbs.domain (heardRun r (catchUp r) (lookAhead r) 0)) (heardRun r (catchUp r) (lookAhead r) 0) (record r) justified (knows r) (honest r) (quick r) :=
    ⟨⟨R.timed, R.chain.finality, R.chain.tied, R.chain.enough⟩, (TodayEpbsQuick.start_from R (fun s => (Set.ncard_pos (Set.toFinite _)).2 (some' s)) few').1, fewOffend gst hc h.healthy, fun s _ => stayed s, old⟩
  have := TodayEpbsQuick.works R
  -- the lock with which `y` signs
  obtain ⟨t, x, hsend, hx, hm⟩ := signAt_released hs
  obtain ⟨n, hev, -⟩ := sign_tick hv hsend hx hm
  have hkl := (List.getElem?_eq_some_iff.1 hev).1
  have hkn : evtTime r k = time r n := evtTime_of_getElem hev
  obtain ⟨j, e, ℓ, E, he, hl, hcall, hE, ⟨Λ, i, Λ', hat⟩, L, hL, hexp, Z, hZ, eZ, hrZ, hEZ⟩ := sign_reads hc hs
  obtain ⟨-, -, -, -, -, hy⟩ := call_event hv he
  have hEh := ((isStore_before hc hkl hy j).signs_lowest (sound hc) hE hat).1
  have high : ∀ {Y : Spot r}, Z ≤ Y → H < (record r).height Y := fun {Y} hY => by
    have h1 : (reading r).record.height ⟨E.root⟩ ≤ (reading r).record.height Y.block := Reading.grows (sound hc) (open_le.1 (hEZ.trans hY))
    change H < (reading r).record.height Y.block
    omega
  have hn : n ≤ 4 * s₀ + (32 * ep.k + 40 * X + 24 * ep.timeout + 52) := by
    by_contra hlt
    have h1 : time r (4 * s₀ + (32 * ep.k + 40 * X + 24 * ep.timeout + 51)) + ((2 : Nat) : Time) * r.1.ΔAC ≤ time r n := by
      rw [← time_add]
      exact mono (by omega)
    rw [hkn] at hka
    rw [Nat.cast_ofNat] at h1
    have h2 : 1 ≤ r.1.ΔAC := hΔ
    linarith
  have early : ∀ {a}, s₀ ≤ a → 4 * a + 1 ≤ n → InTime r X gst s₀ a := fun {a} h1 h2 => by
    refine ⟨h1, by omega, ?_⟩
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [show 4 * (s₀ + b) + 6 = 4 * s₀ + (4 * b + 6) by omega]
    exact by_heal h (by omega)
  have fine'' : ∀ {a}, InTime r X gst s₀ a → ∀ s, s₀ ≤ s → s ≤ a → (outcome r (catchUp r) (lookAhead r) 0).good s := fun ha s h1 h2 =>
    (fine' s h1 ((mono (by omega)).trans (ha.2.2.trans h.reached))).1
  refine ⟨‹_›, R, some', few', fine', H, ?_⟩
  suffices key : ∃ a, InTime r X gst s₀ a ∧ ∃ Y ∈ (parts r (catchUp r) (lookAhead r) 0).holds (heardRun r (catchUp r) (lookAhead r) 0) y a, H < (record r).height Y by
    obtain ⟨a, ha, Y, hY, hYh⟩ := key
    exact ⟨a, ha, fine'' ha, fun s _ => stayed s, old, y, Y, hY, hYh⟩
  obtain ⟨t', ht', hlock⟩ := locks_sign hc (catchUp r) (lookAhead r) 0 he hl hcall hkn hL hexp eZ hrZ
  rcases heard_locked hlock with ⟨h2, Y, hY, hZY⟩ | ⟨h1, w, hw, hZw⟩
  · -- a lock that the node holds
    obtain ⟨j, N, hN⟩ := renewal_of (way := TodayEpbsQuick.way slot Slots.Name.root (record r) (knows r) (heardRun r (catchUp r) (lookAhead r) 0) (mail r)) (dom := TodayEpbs.domain (heardRun r (catchUp r) (lookAhead r) 0))
      (Φ := TodayEpbs.lim (record r) (knows r)) (k := ep.k) (c := ep.c) (committee := committee r (catchUp r) (lookAhead r) 0) (f := record r) (H := H) (q := quick r) ⟨y, Y, hY, high hZY⟩
    have := S.age hN.high hN.firm
    have := hN.time
    exact ⟨(t' - 2) / 4, early (by omega) (by omega), Y, hY, high hZY⟩
  · -- an early confirmation: the node still holds a lock on it after the count
    have hq : Quickly (quick r) ((t' - 1) / 4) w.block := ⟨y, w, hw, le_rfl⟩
    have hage := S.age (high hZw) (.inr hq)
    have ha := early hage (by omega)
    obtain ⟨m, hm⟩ := S.given.start hq
    rw [hm] at hw ha hage
    refine ⟨m + 1, ha, w.block, S.write_held (S.turn (fine'' ha (m + 1) hage le_rfl) hage) (S.fol _ fun i h1 h2 => fine'' ha i h1 h2.le) (by omega) (by have := ep.two_le_c; omega) hw (high hZw), high hZw⟩

/-- **A healthy run of today's ePBS engine is renewed in time.** -/
theorem engineRenews : EngineRenews r := fun _ _ _ hc h =>
  let ⟨o, _, _, _, _, h⟩ := renews hc h
  ⟨o, h⟩

/-- **And it recovers in time.** -/
theorem engineRecovers : EngineRecovers r := by
  intro X gst s₀ hc h
  obtain ⟨o, R, some', few, fine, H, a, ha, hren⟩ := renews hc h
  have off := fewOffend gst hc h.healthy
  obtain ⟨h1, h2, h3⟩ := TodayEpbsQuick.recovers V (Name r) onPayload ep.k ep.c _ slot Slots.Name.root _ (mail r) (record r) justified (knows r) (honest r) (quick r) s₀ H a R some' few off hren
  exact ⟨o, a, ha, h1, h2, h3, TodayEpbsQuick.payloadsReturn V (Name r) onPayload ep.k ep.c _ slot Slots.Name.root _ (mail r) (record r) justified (knows r) (honest r) (quick r) s₀ H a R some' few off hren,
    fun s hs => fine s (ha.1.trans hs)⟩

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.EpbsRun.fewOffend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.fewOffend

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineRecovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineRecovers
end
