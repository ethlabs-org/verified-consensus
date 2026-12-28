module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp

public section

/-! # Nonfinal progress and the drain budget -/

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Blocks
open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- Full participation rules out an honest wake event strictly after GST. -/
theorem restart_event_le_gst_of_healthy {g t : Time} {y : V}
    (hv : (epbsSystem ep V).Valid r)
    (hh : HealthyFor r g)
    (he : Event.restart y t ∈ r.2.events) : t ≤ max g 0 := by
  by_contra! hgt
  have ht : t ≤ r.2.horizon := (hv.in_horizon _ he).2
  have hy : r.2.point.HonestAt y t := hv.honest_only _ he
  have hprev : t - 1 ≤ t := Int.sub_le_self _ (by decide)
  have hy' : r.2.point.HonestAt y (t - 1) := fun hf =>
    hy (r.2.faultyAt_mono hprev hf)
  have hg : max g 0 ≤ t - 1 := Int.le_sub_one_of_lt hgt
  have ha := hh.awake y (t - 1) hg (hprev.trans ht) hy'
  have hw := (hv.restart_at_wake y t he).2
  exact Bool.noConfusion (ha.symm.trans hw.2)

/-- A ready validator selected at a positive slot releases a proposal of that
slot. This uses the readiness window, not Healthy participation. -/
theorem exists_proposed_of_ready {s : Nat} {k : Fin (Fintype.card V)}
    (hs : 0 < s) (hk : k ∈ r.2.sel (.proposer s)) (hv : (epbsSystem ep V).Valid r)
    (hr : ReadyRead ep r (r.2.key k) (slotStart r s)) :
    ∃ i B, Proposed ep r i B ∧ B.proposer = k ∧ B.slot = s := by
  obtain ⟨i, B, hB, hBk, hBs, -⟩ := ready_proposer_proposes hv hs hk hr
  exact ⟨i, B, hB, hBk, hBs⟩

/-- A reset signature strictly after the snapshot is itself the real post-snapshot event
required by the drain premise. -/
theorem post_snapshot_event_of_reset {g a : Time} (hr : IsResetAt r g rh a)
    (ha : resetCut r g < a) :
    ∃ i < r.2.events.length, resetCut r g < evtTime r i ∧ evtTime r i ≤ a := by
  obtain ⟨⟨_, i, _, _, ⟨_, hi, _⟩, _, hia⟩, _⟩ := hr
  exact ⟨i, hi, hia ▸ ha, hia.le⟩

private theorem gst_delay_le_resetCut (g : Time) : max g 0 + r.1.ΔAC ≤ resetCut r g := by
  let Δ := r.1.ΔAC
  let t := max g 0
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hL : 0 < 4 * Δ := Int.mul_pos (by decide) hΔ
  have hq : 0 ≤ t / (4 * Δ) := Int.ediv_nonneg (le_max_right g 0) hL.le
  have hmod := Int.emod_lt_of_pos t hL
  have hdiv := Int.emod_add_mul_ediv t (4 * Δ)
  change t + Δ ≤ 4 * Δ * (((t / (4 * Δ)).toNat + 3 : Nat) : Time)
  push_cast
  rw [Int.toNat_of_nonneg hq]
  nlinarith only [hΔ, hmod, hdiv]

/-- Nonfinal progress supplies a positive opening slot in every complete progress
window. This selects the proposer; it does not yet assert an actual proposal. -/
theorem exists_ready_proposer_slot_of_nonfinal_prog {cap : Capability}
    (hc : cap = .available ∨ cap = .stable) {X : ℕ+} {ready stop t : Time}
    (hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X ready stop r)
    (ht : max ready 0 ≤ t) (hstop : t + (X : Time) * (4 * r.1.ΔAC) ≤ stop)
    (hhorizon : t + (X : Time) * (4 * r.1.ΔAC) ≤ r.2.horizon) :
    ∃ s, t < slotStart r s ∧ slotStart r s ≤ t + (X : Time) * (4 * r.1.ΔAC) ∧
      (r.2.sel (.proposer s)).Nonempty ∧ ∀ k ∈ r.2.sel (.proposer s),
        r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) (r.2.key k) (slotStart r s) ∧
        r.2.point.HonestAt (r.2.key k) (r.2.point.lookAhead r.1.ΔAC (slotStart r s)) := by
  have hr : PatternRecurrence r.2.point r.2.key (fun s => r.2.sel (.proposer s))
      ⟨4 * r.1.ΔAC, Int.mul_pos (by decide) r.1.ΔAC_pos⟩
      ⟨Pattern.single, X, 1⟩ ((epbsSystem ep V).cDur (epbsContract ep) r) ready stop := by
    rcases hc with rfl | rfl <;> exact hp
  have hlen : (⟨Pattern.single, X, 1⟩ : Recurrence).len = X := rfl
  rw [PatternRecurrence, hlen] at hr
  obtain ⟨s, hs, hu, hsel⟩ := hr t ht hstop hhorizon
  refine ⟨s, ?_, ?_, ?_⟩
  · simpa only [TimeGrid.slotTime, slotStart, mul_comm (s : Time)] using hs
  · simpa only [TimeGrid.slotTime, slotStart, mul_comm (s : Time)] using hu
  · have hΔ : r.2.point.env.ΔAC = r.1.ΔAC := rfl
    simpa only [Nat.add_zero, Nat.cast_one, one_mul, TimeGrid.slotTime, slotStart,
      mul_comm (s : Time), HonestReadyIn, hΔ] using hsel 0 (List.mem_singleton_self 0)

theorem slotStart_drain_bounds {a : Time} (ha : 0 ≤ a) :
    a < slotStart r (drainTime ep r a) ∧
      slotStart r (drainTime ep r a) ≤ a + (8 * ep.k + 20 : Nat) * r.1.ΔAC := by
  let Δ := r.1.ΔAC
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hL : 0 < 4 * Δ := Int.mul_pos (by decide) hΔ
  have hq : 0 ≤ a / (4 * Δ) := Int.ediv_nonneg ha hL.le
  have hmod := Int.emod_lt_of_pos a hL
  have hmod₀ := Int.emod_nonneg a hL.ne'
  have hdiv := Int.emod_add_mul_ediv a (4 * Δ)
  change a < 4 * Δ * (((a / (4 * Δ)).toNat + 2 * ep.k + 5 : Nat) : Time) ∧
    4 * Δ * (((a / (4 * Δ)).toNat + 2 * ep.k + 5 : Nat) : Time) ≤
      a + ((8 * ep.k + 20 : Nat) : Time) * Δ
  push_cast
  rw [Int.toNat_of_nonneg hq]
  have h := mul_nonneg (Int.natCast_nonneg ep.k) hΔ.le
  constructor <;> nlinarith only [h, hΔ, hmod, hmod₀, hdiv]

/-- The reset coefficient leaves a complete nonfinal proposer window after both readiness
and the drain, with enough time left over to read the opening. -/
private theorem exists_ready_opening_slot {cap : Capability} (hc : cap = .available ∨ cap = .stable)
    {g a : Time} {X : ℕ+} (hparam : 3 * ep.fgSlots ≤ ep.timeout) (ha : 0 ≤ a)
    (hab : a ≤ (epbsSystem ep V).ready (epbsContract ep) g r + (resetCoeff ep X : Time) * r.1.ΔAC)
    (hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X
      ((epbsSystem ep V).ready (epbsContract ep) g r)
      ((epbsSystem ep V).heal (epbsContract ep) cap X g r) r)
    (hhorizon : (epbsSystem ep V).heal (epbsContract ep) cap X g r ≤ r.2.horizon) :
    ∃ s, drainTime ep r a ≤ s ∧ max g 0 + 4 * r.1.ΔAC ≤ slotStart r s ∧
      slotStart r s + 6 * r.1.ΔAC + 2 ≤ (epbsSystem ep V).heal (epbsContract ep) cap X g r ∧
      (r.2.sel (.proposer s)).Nonempty ∧ ∀ k ∈ r.2.sel (.proposer s),
        r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) (r.2.key k) (slotStart r s) ∧
        r.2.point.HonestAt (r.2.key k) (slotStart r s + r.1.ΔAC) := by
  let Δ := r.1.ΔAC
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  let ready := (epbsSystem ep V).ready (epbsContract ep) g r
  let heal := (epbsSystem ep V).heal (epbsContract ep) cap X g r
  let t := max ready (slotStart r (drainTime ep r a))
  have hready : ready = max g 0 + (epbsSystem ep V).cDur (epbsContract ep) r + 1 := rfl
  have hcl : 12 * Δ ≤ _ := twelve_le_cDur (r := r)
  have hcu : _ ≤ 19 * Δ := cDur_le (r := r)
  have hheal : heal = max g 0 + ((epbsContract ep).params.heal cap X : Time) * Δ := rfl
  have hr₀ : 0 ≤ ready := by
    rw [hready]
    linarith only [hΔ, le_max_right g 0, hcl]
  have hbudget := Int.mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (resetCoeff_fits ep X cap hparam)) hΔ.le
  push_cast at hbudget
  have hbound := (slotStart_drain_bounds (r := r) ha).2
  push_cast at hbound
  have htime : t + (X : Time) * (4 * Δ) + 6 * Δ + 2 ≤ heal := by
    have hR := mul_nonneg (Int.natCast_nonneg (resetCoeff ep X)) hΔ.le
    have hk := mul_nonneg (Int.natCast_nonneg ep.k) hΔ.le
    have hΔ₁ : 1 ≤ Δ := hΔ
    change a ≤ ready + (resetCoeff ep X : Time) * Δ at hab
    change slotStart r (drainTime ep r a) ≤ a + (8 * (ep.k : Time) + 20) * Δ at hbound
    dsimp only [t]
    rw [← max_add_add_right, ← max_add_add_right, ← max_add_add_right]
    refine max_le ?_ ?_ <;> nlinarith only [hready, hcu, hheal, hbudget, hab, hbound, hΔ₁, hR, hk]
  have ht : max ready 0 ≤ t := (max_eq_left hr₀).symm ▸ le_max_left _ _
  have hstop : t + (X : Time) * (4 * Δ) ≤ heal := by linarith only [htime, hΔ]
  obtain ⟨s, hs, hu, hne, hsel⟩ := exists_ready_proposer_slot_of_nonfinal_prog hc hp ht hstop
    (hstop.trans hhorizon)
  have hread : slotStart r s + 6 * Δ + 2 ≤ heal := by linarith only [hu, htime]
  have hslot : drainTime ep r a ≤ s := by
    have hlt := (le_max_right ready (slotStart r (drainTime ep r a))).trans_lt hs
    by_contra! h
    have hL : 0 ≤ 4 * Δ := by positivity
    have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h.le) hL
    exact hlt.not_ge hmul
  refine ⟨s, hslot, ?_, hread, hne, ?_⟩
  · linarith only [hready, hcl, le_max_left ready (slotStart r (drainTime ep r a)), hs, hΔ]
  · intro k hk
    obtain ⟨hr, hh⟩ := hsel k hk
    have hlook : slotStart r s + Δ ≤ r.2.horizon := by linarith only [hread, hhorizon, hΔ]
    exact ⟨hr, (min_eq_left hlook) ▸ hh⟩

/-- Assemble the drained premise from an observed reset, its bounded service, and the
existence of a post-snapshot event by the reset. -/
private theorem drainedFrom_of_reset_service {g a z : Time} {u : Nat}
    (hparam : ep.fgSlots ≤ ep.timeout)
    (hh : HealthyFor r g) (hbd : ResetBound r g rh r.2.horizon)
    (ha : max g 0 + r.1.ΔAC ≤ a) {y₀ : Time} (hr : ResetWithin r g rh a y₀)
    (hs : NetService r g z) (hc : CatchRun r g (2 * r.1.ΔAC))
    (hn : ∀ y k, r.2.point.HonestAt y (evtTime r k) → RestartAt r y k → evtTime r k ≤ z →
      evtTime r k ≤ max g 0)
    (hu : drainTime ep r a ≤ u) (hz : slotStart r u ≤ z) (hzh : z ≤ r.2.horizon) :
    DrainedFrom r g rh a u z := by
  have hΔ := r.1.ΔAC_pos
  have ha₀ : 0 ≤ a := by linarith only [ha, le_max_right g 0, hΔ]
  have hslot : slotStart r (drainTime ep r a) ≤ slotStart r u :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hu) (by linarith only [hΔ])
  have hau := (slotStart_drain_bounds (r := r) ha₀).1.le.trans hslot
  obtain ⟨hcut, t, ht, hta, -⟩ := hr
  have htz := (lt_drain_of_within ha₀ hta).le.trans (hslot.trans hz)
  have haz := hau.trans hz
  obtain ⟨k, hk, hkt, hkt'⟩ := post_snapshot_event_of_reset ht (hbd.cut_lt_reset ht)
  have hg : g ≤ slotStart r u - r.1.ΔAC := by linarith only [ha, le_max_left g 0, hau]
  exact ⟨hparam, hg, hh,
    ⟨hs, ⟨hcut, t, ht, hta, htz⟩, haz, ⟨k, hk, hkt, hkt'.trans htz⟩, hc, hn⟩, hu, hzh, hbd⟩

/-- The drain budget once supplied with an observed bounded reset and network service.
The service input is through the run horizon, since callers may query any later cut. -/
theorem resetHealBudgetSupply_of_observed_reset
    (hreset : ∀ (r : (epbsSystem ep V).Run) g rh cap (X : ℕ+),
      (cap = .available ∨ cap = .stable) → 3 * ep.fgSlots ≤ ep.timeout → RunHealthy r g →
      ResetBound r g rh r.2.horizon →
      let S := epbsSystem ep V
      let K := epbsContract ep
      let heal := S.heal K cap X g r
      S.prog (epbsProgress ep V) K cap X (S.ready K g r) heal r → heal ≤ r.2.horizon →
      ∃ t, IsResetAt r g rh t ∧ resetCut r g < t ∧
        t ≤ S.ready K g r + ((resetCoeff ep X : Time) + 4 * ep.k) * r.1.ΔAC)
    (hservice : ∀ (r : (epbsSystem ep V).Run) g z, RunHealthy r g → z ≤ r.2.horizon →
      NetService r g z ∧ CatchRun r g (2 * r.1.ΔAC) ∧
        ∀ y i, r.2.point.HonestAt y (evtTime r i) → RestartAt r y i → evtTime r i ≤ z →
          evtTime r i ≤ max g 0) : AnyRule.ResetHealBudgetSupply ep V := by
  intro r g cap X hc hparam hh rh hbd S K heal hp hzh
  obtain ⟨t, ht, hafter, htb⟩ := hreset r g rh cap X hc hparam hh hbd hp hzh
  have hΔ := r.1.ΔAC_pos
  -- the floors start `k` slots before the reset, but after the reset cut
  let a := max (t - 4 * r.1.ΔAC * ep.k) (resetCut r g + 1)
  have hcut : resetCut r g < a := Int.add_one_le_iff.mp (le_max_right _ _)
  have hta : t ≤ a + 4 * r.1.ΔAC * ep.k := sub_le_iff_le_add.mp (le_max_left _ _)
  have hready : S.ready K g r = max g 0 + (epbsSystem ep V).cDur (epbsContract ep) r + 1 := rfl
  have hab : a ≤ S.ready K g r + (resetCoeff ep X : Time) * r.1.ΔAC :=
    max_le (by linarith only [htb]) (by
      linarith only [hready, twelve_le_cDur (r := r), (resetCut_bounds (r := r) g).2, hΔ,
        mul_nonneg (Int.natCast_nonneg (resetCoeff ep X)) hΔ.le])
  have ha := (gst_delay_le_resetCut (r := r) g).trans hcut.le
  have ha₀ : 0 ≤ a := by linarith only [ha, le_max_right g 0, hΔ]
  obtain ⟨s, hs, hg, hread, hn, hready⟩ :=
    exists_ready_opening_slot hc hparam ha₀ hab hp hzh
  have hslot : slotStart r (drainTime ep r a) ≤ slotStart r s :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hs) (by linarith only [hΔ])
  have hda := (slotStart_drain_bounds (r := r) ha₀).1
  have htr : t ≤ heal := by linarith only [hread, hslot, lt_drain_of_within ha₀ hta, hΔ]
  have hr : ResetWithin r g rh a heal := ⟨hcut, t, ht, hta, htr⟩
  obtain ⟨j, hj, hjc, hjt⟩ := post_snapshot_event_of_reset ht hafter
  obtain ⟨k, hk⟩ := hn
  obtain ⟨hkready, hkhonest⟩ := hready k hk
  have hlo : 0 ≤ slotStart r s := by linarith only [hg, le_max_right g 0, hΔ]
  have hhi : slotStart r s ≤ r.2.horizon := by linarith only [hread, hzh, hΔ]
  have hspos : 0 < s := by
    by_contra h
    have hzero := Nat.eq_zero_of_not_pos h
    have hlt := hda.trans_le hslot
    rw [hzero, slotStart] at hlt
    exact ha₀.not_gt (by simpa using hlt)
  obtain ⟨i, B, hpB, hBk, hBs⟩ := exists_proposed_of_ready
    hspos hk hh.clean.1 ⟨hlo, hhi, hkready⟩
  have hB : HonestProposal r i B := ⟨hpB, by rwa [hBk, hBs]⟩
  refine ⟨a, hr, hab, ⟨j, hj, hjc, hjt.trans htr⟩, ?_, ?_, i, B, hB, ?_⟩
  · intro u z hu hz hbound
    obtain ⟨hnet, hcatch, hrestart⟩ := hservice r g z hh hbound
    exact drainedFrom_of_reset_service (by omega) hh.healthy hbd ha hr
      hnet hcatch hrestart hu hz hbound
  · linarith only [hread, hslot]
  · rw [hBs]
    refine ⟨hs, hg, ?_, hread⟩
    linarith only [hread, hzh]

end Consensus.EpbsGoldilocks

end
