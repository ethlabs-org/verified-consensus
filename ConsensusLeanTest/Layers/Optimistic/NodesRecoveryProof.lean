module
public import ConsensusLeanTest.Layers.Optimistic.NodesRecovery
import ConsensusLeanTest.Layers.Check.NodesPaper
import ConsensusLeanTest.Layers.Check.QuickRecovery
import ConsensusLeanTest.Layers.Optimistic.NodesGlue

public section

/-! # Recovery of nodes that confirm early: the proof

A renewed run of nodes gives a renewed run on paper in the same slot (`quickNodesRun`). The locks
that bind a vote are the same there, 2 delays into each slot (`Link.fit`). -/

namespace Consensus.Layers.Optimistic

open Chain TodayCalls

theorem nodesRecover {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} :
    NodesRecover V B k c := by
  intro committee x r finals g H a hk hc hx hf ha hq few hfew hren
  obtain ⟨runs, ref, sub⟩ := quickNodesRun V B k c committee x r finals hk hc hx hf ha hq
  obtain ⟨v, X, hX, hH⟩ := hren.raised
  have R := (Link.fit hf (by omega) v a).rel
  have hX := (Link.rel_blocks (H := Link.lk r v (4 * a + 2)) R).subset hX
  obtain ⟨⟨safe, live, final⟩, qs, ql⟩ := recovers committee x.rank r.paper x.record x.justified
    r.knows r.honest (writes r) g H a runs few hfew ⟨hren.good, fun s hs v hv i h1 h2 =>
      (hren.stayed s hs v (hv.resolve_right fun h => absurd h.1 (by decide)) i h1 h2).imp_right
        fun h => ⟨rfl, h⟩, fun v b hb => hren.old v b (by
          change b ∈ (r.at v (4 * g + 2)).known.chains at hb
          rwa [show r.at v (4 * g + 2) = r.state v (4 * g + 2) from
            ite_eq_right fun h => absurd h.1 (by omega)] at hb), v, X, hX, hH⟩
  exact ⟨ref.safe safe, ref.live live, quickSafe ref qs, quickLive ref ql, fun v s C hs hC n hn u =>
    final_down sub (final v s C (ref.settled hs) ((ref.confirms ..).1 hC) n (ref.goodFrom hn) u)⟩

end Consensus.Layers.Optimistic
end
