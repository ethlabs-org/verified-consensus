module
public import ConsensusLeanTest.Layers.Slots.EpbsShownObligations
import ConsensusLeanTest.Layers.Slots.EpbsClock
import ConsensusLeanTest.Layers.Slots.EpbsShows
import ConsensusLeanTest.Layers.Slots.EpbsSituations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # What a ready user read before an outage stays

* `ready_reads`: who is ready at a time ticks at this time, so it is asked at the end of it.
* `persists_of`: what it reads before an outage every ready user reads from 9 delays after it on,
  if the ledger follows the place that is shown (`LedgerRead`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V]

/-- **A ready user asks right after the last event of the time.** A node that is awake ticks at every time, so its clock shows this time. -/
theorem ready_reads (hc : Clean r) {v : V} {t : Time} (h0 : 0 ≤ t) (ht : t ≤ r.2.horizon) (h : r.2.point.Ready (catchUp r) v t) :
    (display r).reads v ((reads r.2).endCut t) ∧ r.2.cutTime ((reads r.2).endCut t) = t := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hh, ha⟩ := h
  have hle : r.2.cutTime ((reads r.2).endCut t) ≤ t := cutTime_endCut_le hv h0
  have hi : (reads r.2).endCut t ≤ r.2.events.length := Nat.findGreatest_le _
  set i := (reads r.2).endCut t with hi'
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ((show r.2.ExecutionValid from hv).tick_total v t h0 ht hh (ha t (max_le h0 (by linarith [show catchUp r = 19 * r.1.ΔAC from rfl])) le_rfl))
  have hkl := (List.getElem?_eq_some_iff.1 hk).1
  have hkt : evtTime r k = t := evtTime_of_getElem hk
  have hki : k < i := event_lt_endCut hkl hkt.le
  have hti : r.2.cutTime i = t := le_antisymm hle (hkt.symm.le.trans ((event_side hv hi hkl).1 hki))
  have clock : ∀ n, k + 1 ≤ n → n ≤ i → t ≤ (Reads.atCut r v n).time ∧ (Reads.atCut r v n).time ≤ t := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => time_succ (fun e he _ => by rw [hk] at he; cases he; exact ⟨le_rfl, le_rfl⟩) (.inr ⟨t, hk⟩)
    | succ n hn ih =>
      intro hni
      refine time_succ (fun e he _ => ?_) (.inl (ih (Nat.le_of_succ_le hni)))
      have hnl := (List.getElem?_eq_some_iff.1 he).1
      rw [← evtTime_of_getElem he]
      exact ⟨hkt.symm.le.trans (evtTime_mono hv (Nat.le_of_succ_le hn) hnl), ((event_side hv hi hnl).1 hni).trans hti.le⟩
  have h1 := clock i hki le_rfl
  refine ⟨⟨hi, (le_antisymm h1.2 h1.1).trans hti.symm, by rw [hti]; exact hh, ?_⟩, hti⟩
  rw [hti]
  intro u a b
  refine ha u (max_le ((mul_nonneg (Int.natCast_nonneg _) hΔ.le : 0 ≤ time r _).trans a) (le_trans ?_ a)) b
  have h2 := (step_time hv hi).2
  rw [hti] at h2
  have h3 : time r (step r i + 1) ≤ time r (4 * (slotAt (step r i) - 1) + 10) := time_mono (by unfold slotAt; omega)
  have h4 : time r (4 * (slotAt (step r i) - 1) + 10) = time r (4 * (slotAt (step r i) - 1)) + 10 * r.1.ΔAC := by unfold time; push_cast; ring
  have h5 : catchUp r = 19 * r.1.ΔAC := rfl
  linarith

/-- **What a ready user read before an outage stays**, if the ledger follows the place that is shown. -/
theorem persists_of (hL : ∀ [Ordered r], LedgerRead r) (hc : Clean r) {T b₀ b₁ : Time} (h : Consensus.Outage (epbsLeaders ep) (epbsAdvert ep) r.2 T b₀ b₁) :
    (reads r.2).ProtectedReadyFrom (catchUp r) .confirmed .confirmed T (b₁ + 9 * r.1.ΔAC) := by
  intro v hv t ht hz w hw
  have hx := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  obtain ⟨hn, _, few, m, e, -, hm, -, he, hout, fine⟩ := engineOutageGood T b₀ b₁ hc h
  obtain ⟨⟨h0, hT, h01, -⟩, -⟩ := h
  have hT : T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ := hT
  have hz : t ≤ r.2.horizon := hz
  have hTt : T ≤ t := by
    have := mul_nonneg (Int.natCast_nonneg (4 * ep.k + 6)) hΔ.le
    linarith
  obtain ⟨R₀, e₀⟩ := ready_reads hc h0 (hTt.trans hz) hv
  obtain ⟨R₁, e₁⟩ := ready_reads hc (h0.trans hTt) hz hw
  change (reads r.2).read .confirmed v ((reads r.2).endCut T) <+: (reads r.2).read .confirmed w ((reads r.2).endCut t)
  set i₀ := (reads r.2).endCut T
  set i₁ := (reads r.2).endCut t
  have s₀ := step_time hx R₀.1
  have s₁ := step_time hx R₁.1
  rw [e₀] at s₀
  rw [e₁] at s₁
  have lt : ∀ {a b : Nat}, time r a < time r b → a < b := fun h => by
    by_contra h1
    exact absurd h (not_lt.2 (time_mono (not_lt.1 h1)))
  have add : ∀ a b : Nat, time r (a + b) = time r a + (b : Time) * r.1.ΔAC := fun a b => by unfold time; push_cast; ring
  -- the slots of the two reads
  have a1 : step r i₀ + (4 * ep.k + 6) < 4 * m + 6 := lt (by rw [add]; linarith)
  have a2 : 4 * e + 1 + 5 < step r i₁ + 1 := lt (by rw [add]; push_cast; linarith)
  have a3 : e < slotAt (step r i₁) := by unfold slotAt; omega
  have reach : ∀ q ≤ step r i₁, time r q ≤ r.2.horizon := fun q hq => ((time_mono hq).trans s₁.1).trans hz
  have O := hout (reach _ (by omega))
  obtain ⟨-, S, -⟩ := engineShows (longCatchUp r) (lookAhead r) (lookBack r) hc (by linarith [show lookAhead r = 5 * r.1.ΔAC from rfl]) (.inr (by
    rw [show lookBack r = ((12 * ep.k + 7 : Nat) : Time) * r.1.ΔAC from rfl]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ 12 * ep.k + 7)) hΔ.le)) hn few
  have C₀ := shownRead hc v i₀ R₀.1 R₀.2.2.1
  have C₁ := shownRead hc w i₁ R₁.1 R₁.2.2.1
  have key := (S m e v i₀ _ ⟨O.before, O.last, O.short, O.binds, O.stayed⟩ (show step r i₀ / 4 + 1 + ep.k ≤ m by omega) R₀ C₀.1).1 w i₁ a3
    (fun i h1 h2 => (fine i (.inr h1) (reach _ (by have h2 : i ≤ slotAt (step r i₁) := h2; unfold slotAt at h2; omega))).1) R₁
  obtain ⟨ledger, grow, same⟩ := hL hc
  rw [same v i₀ R₀.1 R₀.2.2.1, same w i₁ R₁.1 R₁.2.2.1]
  exact grow _ _ (C₁.2 key) ⟨w, i₁, R₁.1, shown_has hc R₁.1 R₁.2.2.1⟩

end Consensus.Layers.Slots.EpbsRun
end
