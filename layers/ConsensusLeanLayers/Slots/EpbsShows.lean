module
public import ConsensusLeanLayers.Slots.EpbsFed
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsShownObligations
import ConsensusLeanLayers.Check.EpbsOutput
import ConsensusLeanLayers.Slots.EpbsAsksRead
import ConsensusLeanLayers.Slots.EpbsBackedRuns
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsRuns
import ConsensusLeanLayers.Slots.EpbsKeepLocks
import ConsensusLeanLayers.Slots.EpbsLooks
import ConsensusLeanLayers.Slots.EpbsOutput
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # What users of today's ePBS engine see

* `shownRead`: a node shows the common part of its record and its head.
* `users_see` and `engineShows`: from a good start this is safe, has all that was confirmed, is
  live, and survives an outage, for any quorum rule and for a fixed set. It follows from the claims
  of the level (`TodayEpbsQuick.OutputClaims`), since after every event the engine is as the level
  says (`engine_asks`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V]

/-- The state of an honest node after `i` events is in order, at the time of the last one. -/
private theorem good_now (hc : Faithful r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : Good (r.2.cutTime i) (cutAt r v i) :=
  good_atCut hc.exec hi (cutTime_pos hc.exec hi) (fun _ hk => (event_side hc.exec hi (hk.trans_le hi)).1 hk) hh

/-- The head that a node shows is one of its blocks, above its root. -/
private theorem head_in [Ordered r] (hc : Faithful r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : In Slots.Name.root (cutAt r v i).fg.toFrame (headThen r v i) := by
  have g := good_now hc hi hh
  set A := (cutAt r v i).ac
  set Φ := (cutAt r v i).fg.toFrame
  set t := (Reads.atCut r v i).time
  have hF : Φ.F ∈ Φ.tree := ⟨(Goldilocks.Store.cache_invariants _ _ _ _ g.fine.reach).1, .refl⟩
  have h1 := outputHead_extends_anchor (sp := params r) (A := A) (t := t) hF
  rw [← node_spot (r := r) (AC.anchor (params r) A Φ t)] at h1
  obtain ⟨Y, h2, h3, -⟩ := ((g.sees hc).extends_node (X := spot r (AC.anchor (params r) A Φ t)) (AC.anchor_root (sp := params r) (A := A) (t := t) hF)).1 h1
  change In Slots.Name.root Φ (spot r (AC.outputHead (params r) A Φ t))
  rwa [← h2, spot_node]

/-- **What is shown is the common part** of the record and the head. -/
theorem shown_read [Ordered r] (hc : Faithful r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : IsGreatest {C | (display r).Shows v i C} (shown r v i) := by
  classical
  have g := good_now hc hi hh
  have F := g.inFrame hc
  set A := (cutAt r v i).ac
  set Φ := (cutAt r v i).fg.toFrame
  set t := (Reads.atCut r v i).time
  have e1 : headThen r v i = spot r (AC.outputHead (params r) A Φ t) := rfl
  have e2 : shown r v i = spot r (AC.refinedTip (params r) A Φ t) := rfl
  obtain ⟨T, h1, h2⟩ := tip_is (sp := params r) (t := t) (g.sees hc) (E := spot r A.latestConfirmed) (H := headThen r v i) (R := (display r).kept v i) (node_spot _) (by rw [e1, node_spot]) (head_in hc hi hh) (by
    have key : In Slots.Name.root Φ (spot r A.latestConfirmed) ↔ InTree ((display r).has v i) ((display r).root v i) ((display r).record v i) := F _
    by_cases h : In Slots.Name.root Φ (spot r A.latestConfirmed)
    · exact .inl ⟨ite_eq_left (key.1 h), h⟩
    · exact .inr ⟨ite_eq_right (mt key.2 h), h⟩)
  rw [e2, ← h1, spot_node]
  exact h2

theorem shownRead [Ordered r] : ShownRead r := fun hc _ _ hi hh => shown_read hc hi hh

/-- It extends the root of the node. -/
theorem root_shown [Ordered r] (hc : Faithful r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : (display r).root v i ≤ shown r v i := by
  refine (shown_read hc hi hh).2 ⟨?_, ((good_now hc hi hh).sees hc).root_le (head_in hc hi hh)⟩
  unfold Chain.Display.kept orRoot
  split
  · rename_i h; exact h.2
  · exact le_rfl

/-- It is one of the blocks of the node. -/
theorem shown_has [Ordered r] (hc : Faithful r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : shown r v i ∈ (display r).has v i := by
  have S := (good_now hc hi hh).sees hc
  have h := head_in hc hi hh
  obtain ⟨C, hC, e⟩ := S.down h (shown_read hc hi hh).1.2 (block_le (root_shown hc hi hh))
  exact ⟨C, hC.1, e⟩

/-- **What users see is safe and has all that was confirmed**: the conclusion of `EngineShows`. -/
@[expose] def UsersSee [Ordered r] (c W η : Time) : Prop :=
  let o := outcome r c W η
  let o' := (quick r).either o
  let d := display r
  d.Guarantees o' ep.k ep.k (outages := False) ∧
    (∀ m e u i C, o'.Outage ep.k ep.k m e → d.next i + ep.k ≤ m + 1 → d.reads u i → d.Shows u i C →
      (∀ v j, e < d.slot j → o'.GoodFrom e (d.slot j) → d.reads v j → d.Shows v j C) ∧
        ∀ v, (∀ s, m < s + ep.k → s ≤ m → v ∈ o'.awake s) → ∀ j, m < d.slot j → d.slot j ≤ e → d.next j ≤ e + 1 → d.reads v j → ∀ D, d.Shows v j D → OneChain C D) ∧
      ∀ v s C, o.Settled ep.k 0 s → (quick r).Shows v s C → ∀ i, s ≤ d.slot i → d.reads v i → o.Settled ep.k 0 (d.slot i) → d.Shows v i C

/-- **What users see** is safe and has all that was confirmed, from a good start, for any quorum rule. -/
theorem users_see [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) (hF : NoneAlone r) {c W η : Time} (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η)
    (few : Today.FewOthers (committee r c W η) (heardRun r c W η)) : UsersSee (r := r) c W η := by
  unfold UsersSee
  intro o o' d
  have R := allRuns hc ho hF c hW hη
  have same : ∀ {v i}, d.reads v i → ∀ C, ((Optimistic.Moments.display (moments r) (quick r) (heardRun r c W η) (parts r c W η) (headThen r)).Shows v i C ↔ d.Shows v i C) := fun h C => asked_shows R hc h C
  obtain ⟨G, once⟩ := TodayEpbsQuick.outputClaims V (Name r) onPayload ep.k ep.c Nat (committee r c W η) slot Slots.Name.root (heardRun r c W η) (mail r) (decided r) justified (knows r) Set.univ (quick r) (moments r) (headThen r)
    (paperRuns hc ho hF c hW hη).1 few (engine_asks hc ho hW hη R)
  refine ⟨⟨fun u t C h1 h2 h3 h4 => ?_, fun s u C h1 h2 v t h3 h4 h5 h6 => (same h4 C).1 (G.hasAll s u C h1 h2 v t h3 h4 h5 h6),
    fun s p Q h1 h2 h3 v t h4 h5 h6 => (same h5 _).1 (G.live s p Q h1 h2 h3 v t h4 h5 h6), False.elim⟩, fun m e u i C h1 h2 h3 h4 => ?_, fun v s C h1 h2 i h3 h4 h5 => (same h4 C).1 (once v s C h1 h2 i h3 h4 h5)⟩
  · obtain ⟨a, b, x⟩ := G.safe u t C h1 h2 h3 ((same h2 C).2 h4)
    exact ⟨fun v t' C' k1 k2 k3 k4 => a v t' C' k1 k2 k3 ((same k2 C').2 k4), fun t' k1 k2 k3 => (same k2 C).1 (b t' k1 k2 k3), fun v t' k1 k2 k3 => (same k2 C).1 (x v t' k1 k2 k3)⟩
  · obtain ⟨a, b⟩ := G.survives trivial m e u i C h1 h2 ((same h3 C).2 h4)
    exact ⟨fun v j k1 k2 k3 => (same k3 C).1 (a v j k1 k2 k3), fun v k1 j k2 k3 k4 k5 D k6 => b v k1 j k2 k3 k4 D ((same k5 D).2 k6)⟩

/-- **A payload that is out gets in**, from a good start, for any quorum rule. -/
theorem payloads_get_in [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) (hF : NoneAlone r) {c W η : Time} (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η)
    (few : Today.FewOthers (committee r c W η) (heardRun r c W η)) : Takes r c W η ep.k 0 := by
  have R := allRuns hc ho hF c hW hη
  have h := TodayEpbsQuick.taken_start (paperRuns hc ho hF c hW hη).1 few (engine_asks hc ho hW hη R)
  exact ⟨h.next, fun n C h1 h2 v m h3 h4 h5 => (asked_shows R hc h4 C).1 (h.voted n C h1 h2 v m h3 h4 h5), h.agreed, h.reported, h.ahead⟩

/-- The same for a fixed set. -/
theorem engineShows [Ordered r] : EngineShows r := fun _ _ _ hc hW hη hn few =>
  users_see hc (honest_nonempty hn) (noneAlone_of hc hn) hW hη few

/-- info: 'Consensus.Layers.Slots.EpbsRun.shownRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shownRead
/-- info: 'Consensus.Layers.Slots.EpbsRun.engineShows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms engineShows

end Consensus.Layers.Slots.EpbsRun
end
