module
public import ConsensusLeanTest.Layers.Slots.EpbsKeeps
public import ConsensusLeanTest.Layers.Slots.EpbsRunObligations
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.Nodes
import ConsensusLeanTest.Layers.Slots.EpbsResults
import ConsensusLeanTest.Layers.Slots.EpbsSaved
import ConsensusLeanTest.Layers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import Mathlib.Tactic.Ring

public section

/-! # What an ePBS node finds when it counts a slot

A node counts slot `s` at its tick 6 delays after the start of the slot. `results` says that it
saves the highest place that the votes confirm, if there is one, and `asleep` that a node that slept
in between saves nothing. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run} [Ordered r] (c W η : Time)

omit [Ordered r] in
theorem spot_node (X : Spot r) : spot r (EpbsRules.node Slots.Name.root X) = X := by
  obtain ⟨⟨a⟩, q⟩ := X
  cases q <;> rfl

omit [Ordered r] in
/-- The slot of the time when slot `s` is counted. -/
theorem slot_count (s : Nat) : (params r).slot (time r (4 * s + 6)) = s + 1 ∧ time r (4 * s + 6) = (params r).ts ((params r).slot (time r (4 * s + 6)) : Int) + 2 * (params r).Δ := by
  have hΔ := r.1.ΔAC_pos
  have h1 : time r (4 * s + 6) = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC := by unfold time; push_cast; ring
  have h2 : (params r).slot (time r (4 * s + 6)) = s + 1 := by
    refine ProtocolBlocks.slot_of_mem (params r) (s + 1) ?_ ?_
    · change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ _; rw [h1]; linarith
    · change _ < 4 * r.1.ΔAC * ((s + 1 + 1 : Nat) : Int); rw [h1]; push_cast; nlinarith
  exact ⟨h2, by rw [h2]; exact h1⟩

/-- **What an awake node saves** for a slot: what it finds at its tick. -/
theorem result_awake (hv : (epbsSystem ep V).Valid r) {v : V} {s : Nat} (hu : v ∈ (run r c W η).awake s) :
    let m := atTick r v (4 * s + 6)
    (run r c W η).result v s = (Confirmation.getConfirmation m.fg.toFrame s (EpbsRules.counts (params r) m.ac m.fg.toFrame s)).map (spot r) := by
  intro m
  obtain ⟨⟨hh, haw⟩, hhor⟩ : v ∈ (epbsToday r c W η).up s 6 ∧ time r (4 * s + 6) ≤ r.2.horizon := hu.resolve_right fun h => absurd h.1 (by omega)
  have hle : time r (4 * s) ≤ time r (4 * s + 6) := time_mono (by omega)
  have h0 : 0 ≤ time r (4 * s + 6) := mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.1 (hv.tick_total v _ h0 hhor hh (haw _ hle le_rfl))
  have hi := (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨e1, e2⟩ := slot_count (r := r) s
  have hj : AC.joined (paramsOf r v) (Reads.atCut r v i).node.ac (time r (4 * s + 6)) := by
    refine (restart_le_of_awake_tick hv he (a := time r (4 * s)) haw).trans (WithBot.coe_le_coe.2 (le_of_eq ?_))
    change _ = 4 * r.1.ΔAC * (((params r).slot (time r (4 * s + 6)) : Int) - 1)
    rw [e1]; unfold time; push_cast; ring
  rw [result_eq hv c W η (i := i + 1) hi fun k hk hk' => by
    have := (hv.nodup.getElem_inj_iff (hi := (List.getElem?_eq_some_iff.1 hk').1) (hj := hi)).1 ((List.getElem?_eq_some_iff.1 hk').2.trans (List.getElem?_eq_some_iff.1 he).2.symm)
    omega]
  have e1' : (paramsOf r v).slot (time r (4 * s + 6)) = s + 1 := e1
  rw [(tick_event_saved hv he).1, ite_eq_left ⟨hj, e2, by rw [e1']; omega⟩, e1', Nat.add_sub_cancel, Function.update_self, atTick_eq hv he]
  rfl

omit [Ordered r] in
theorem fit_counts {t : Time} {m : Moment r} (h : Good t m) (s : Nat) : EpbsRules.Fit m.fg.toFrame s (EpbsRules.counts (params r) m.ac m.fg.toFrame s) :=
  EpbsRules.fit_view (sp := params r) (Φ := m.fg.toFrame) m.ac s (Goldilocks.AC.ETime.of ((params r).ts s + 2 * (params r).Δ)) (Goldilocks.Store.frame_realization _ _ _ _ h.fine.reach).coherent.1

/-- Below a place there are finitely many. -/
theorem finite_below (hc : Clean r) (X : Spot r) : ({Y | Y ≤ X} : Set (Spot r)).Finite := by
  refine (((Reading.finite_below (sound hc) X.block).prod (Set.toFinite ({.open, .paid, .missed} : Set Payload))).image fun x => (⟨x.1, x.2⟩ : Spot r)).subset fun Y hY => ?_
  exact ⟨(Y.block, Y.payload), ⟨TodayEpbs.block_le hY, by cases Y.payload <;> simp⟩, rfl⟩

/-- **The result of a slot** is the highest place that the votes confirm, if there is one (`Chain.Run.Follows.results`). -/
theorem results (hc : Clean r) {s : Nat} {v : V} (hu : v ∈ (run r c W η).awake s) (C : Spot r) :
    (∃ D, C ≤ D ∧ (EpbsRun.at r v (4 * s + 6)).root ≤ D ∧ Majority (fun _ A => A.ncard) s ((run r c W η).look v s 2 (4 * s + 6)).resolved ((run r c W η).seen v s 6) D) ↔
      ∃ R, (run r c W η).result v s = some R ∧ C ≤ R := by
  have hv := hc.exec
  obtain ⟨⟨hh, haw⟩, hhor⟩ : v ∈ (epbsToday r c W η).up s 6 ∧ time r (4 * s + 6) ≤ r.2.horizon := hu.resolve_right fun h => absurd h.1 (by omega)
  have hg := good_atTick (r := r) hv hh
  have votes := count_votes hc c W η hh fun u a b => haw u ((time_mono (by omega)).trans a) b
  obtain ⟨h1, h2⟩ := EpbsRules.result_iff (hg.sees hc) votes (fit_counts hg s)
  rw [result_awake c W η hv hu, at_eq (by omega)]
  constructor
  · rintro ⟨D, hCD, hr, hD⟩
    obtain ⟨R, hR⟩ : ∃ R, IsGreatest {C | (atTick r v (4 * s + 6)).root ≤ C ∧ Majority (fun _ A => A.ncard) s ((run r c W η).look v s 2 (4 * s + 6)).resolved ((run r c W η).seen v s 6) C} R := by
      obtain ⟨R, hR⟩ := Consensus.Layers.Node.greatest (Paper.numbersCount V) (TodayEpbs.tree (Reading.tree (sound hc))) (finite_below hc) (fun _ h => (seen_keeps c W η hv le_rfl hu (by omega : 2 ≤ 6)).1 h.1) hD
      exact ⟨R, ⟨hr.trans (hR.2 hD), hR.1⟩, fun Y hY => hR.2 hY.2⟩
    exact ⟨R, by rw [h1 R hR, Option.map_some, spot_node], hCD.trans (hR.2 ⟨hr, hD⟩)⟩
  · rintro ⟨R, e, hCR⟩
    obtain ⟨x, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨R, rfl, hR⟩ := h2 x e1
    rw [spot_node] at hCR
    exact ⟨R, hCR, hR.1⟩

omit [Ordered r] in
/-- **A node that did not count has no result** (`Chain.Run.Follows.asleep`). -/
theorem asleep (hv : (epbsSystem ep V).Valid r) {s : Nat} {v : V} (hu : v ∉ (run r c W η).awake s) : (run r c W η).result v s = none := by
  classical
  by_contra h
  have h : savedAt r v r.2.events.length s ≠ none := fun e => h (congrArg (Option.map (spot r)) e)
  obtain ⟨i, hi, he⟩ : ∃ i < r.2.events.length, r.2.events[i]? = some (.tick v (time r (4 * s + 6))) := by
    by_contra hn
    push Not at hn
    exact h (saved_early hv hn)
  have hone : ∀ k, r.2.events[k]? = some (.tick v (time r (4 * s + 6))) → k = i := fun k hk' =>
    (hv.nodup.getElem_inj_iff (hi := (List.getElem?_eq_some_iff.1 hk').1) (hj := hi)).1 ((List.getElem?_eq_some_iff.1 hk').2.trans (List.getElem?_eq_some_iff.1 he).2.symm)
  rw [saved_late hv (i := i + 1) hi fun k hk _ hk' => by have := hone k hk'; omega] at h
  have h1 := saved_early hv (y := v) (i := i) (j := s) fun k hk hk' => by have := hone k hk'; omega
  rw [(tick_event_saved hv he).1] at h
  split at h
  swap
  · exact h h1
  rename_i hc
  have e1 : (paramsOf r v).slot (time r (4 * s + 6)) = s + 1 := (slot_count (r := r) s).1
  have ht := evtTime_of_getElem he
  have hs : r.2.SendsAt v i (evtTime r i) := .inl (ht ▸ he)
  have haw := joined_awake hv hs (ht ▸ hc.1)
  rw [show evtTime r i = time r (4 * s + 6) from ht, e1] at haw
  refine hu (.inl ⟨⟨hv.honest_only _ (List.mem_of_getElem? he), haw⟩, ?_⟩)
  exact (hv.in_horizon _ (List.mem_of_getElem? he)).2

end Consensus.Layers.Slots.EpbsRun
end
