module
public import ConsensusLeanTest.Layers.Slots.EpbsShownObligations
import ConsensusLeanTest.Layers.Check.EpbsOutput
import ConsensusLeanTest.Layers.Slots.EpbsAsksRead
import ConsensusLeanTest.Layers.Slots.EpbsEngine
import ConsensusLeanTest.Layers.Slots.EpbsHeard
import ConsensusLeanTest.Layers.Slots.EpbsKeepLocks
import ConsensusLeanTest.Layers.Slots.EpbsLooks
import ConsensusLeanTest.Layers.Slots.EpbsOutput
import ConsensusLeanTest.Layers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # What users of today's ePBS engine see

* `shownRead`: a node shows the common part of its record and its head.
* `engineShows`: from a good start this is safe, has all that was confirmed, is live, and survives
  an outage. It follows from the claims of the level (`TodayEpbsQuick.OutputClaims`), since after
  every event the engine is as the level says (`asksRead`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V]

/-- The state of an honest node after `i` events is in order, at the time of the last one. -/
private theorem good_now (hc : Clean r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : Good (r.2.cutTime i) (cutAt r v i) :=
  good_atCut hc.exec hi (cutTime_pos hc.exec hi) (fun _ hk => (event_side hc.exec hi (hk.trans_le hi)).1 hk) hh

/-- The head that a node shows is one of its blocks, above its root. -/
private theorem head_in [Ordered r] (hc : Clean r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : In Slots.Name.root (cutAt r v i).fg.toFrame (headThen r v i) := by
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
theorem shownRead [Ordered r] : ShownRead r := by
  classical
  intro hc v i hi hh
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

/-- It extends the root of the node. -/
theorem root_shown [Ordered r] (hc : Clean r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : (display r).root v i ≤ shown r v i := by
  refine (shownRead hc v i hi hh).2 ⟨?_, ((good_now hc hi hh).sees hc).root_le (head_in hc hi hh)⟩
  unfold Chain.Display.kept orRoot
  split
  · rename_i h; exact h.2
  · exact le_rfl

/-- It is one of the blocks of the node. -/
theorem shown_has [Ordered r] (hc : Clean r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : shown r v i ∈ (display r).has v i := by
  have S := (good_now hc hi hh).sees hc
  have h := head_in hc hi hh
  obtain ⟨C, hC, e⟩ := S.down h (shownRead hc v i hi hh).1.2 (block_le (root_shown hc hi hh))
  exact ⟨C, hC.1, e⟩

/-- **What users see** is safe and has all that was confirmed, from a good start. -/
theorem engineShows [Ordered r] : EngineShows r := by
  intro c W η hc hW hη hn few o o' d
  obtain ⟨_, hR, -⟩ := heardRuns (engineRuns r) c W η hc hW hη hn
  obtain ⟨_, R, -⟩ := engineRuns r c W η hc hW hη hn
  have same : ∀ {v i}, d.reads v i → ∀ C, ((Optimistic.Moments.display (moments r) (quick r) (heardRun r c W η) (parts r c W η) (headThen r)).Shows v i C ↔ d.Shows v i C) := fun h C => asked_shows R hc h C
  obtain ⟨G, once⟩ := TodayEpbsQuick.outputClaims V (Name r) onPayload ep.k ep.c Nat (committee r c W η) slot Slots.Name.root (heardRun r c W η) (mail r) (record r) justified (knows r) (honest r) (quick r) (moments r) (headThen r) hR few (engine_asks hc hW hη hn)
  refine ⟨⟨fun u t C h1 h2 h3 h4 => ?_, fun s u C h1 h2 v t h3 h4 h5 h6 => (same h4 C).1 (G.hasAll s u C h1 h2 v t h3 h4 h5 h6),
    fun s p Q h1 h2 h3 v t h4 h5 h6 => (same h5 _).1 (G.live s p Q h1 h2 h3 v t h4 h5 h6), False.elim⟩, fun m e u i C h1 h2 h3 h4 => ?_, fun v s C h1 h2 i h3 h4 h5 => (same h4 C).1 (once v s C h1 h2 i h3 h4 h5)⟩
  · obtain ⟨a, b, x⟩ := G.safe u t C h1 h2 h3 ((same h2 C).2 h4)
    exact ⟨fun v t' C' k1 k2 k3 k4 => a v t' C' k1 k2 k3 ((same k2 C').2 k4), fun t' k1 k2 k3 => (same k2 C).1 (b t' k1 k2 k3), fun v t' k1 k2 k3 => (same k2 C).1 (x v t' k1 k2 k3)⟩
  · obtain ⟨a, b⟩ := G.survives trivial m e u i C h1 h2 ((same h3 C).2 h4)
    exact ⟨fun v j k1 k2 k3 => (same k3 C).1 (a v j k1 k2 k3), fun v k1 j k2 k3 k4 k5 D k6 => b v k1 j k2 k3 k4 D ((same k5 D).2 k6)⟩

/-- info: 'Consensus.Layers.Slots.EpbsRun.shownRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shownRead
/-- info: 'Consensus.Layers.Slots.EpbsRun.engineShows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms engineShows

end Consensus.Layers.Slots.EpbsRun
end
