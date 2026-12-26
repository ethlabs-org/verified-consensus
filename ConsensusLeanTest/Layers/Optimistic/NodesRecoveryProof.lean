module
public import ConsensusLeanTest.Layers.Optimistic.NodesRecovery
import ConsensusLeanTest.Layers.Check.NodesPaper
import ConsensusLeanTest.Layers.Check.NodesRead
import ConsensusLeanTest.Layers.Check.QuickRecovery
import ConsensusLeanTest.Layers.Optimistic.NodesGlue

public section

/-! # Recovery of nodes that confirm early: the proof

A run of nodes gives a run on paper (`quickNodesRun`). A lock that a node holds at some moment comes
from one that it held on paper by then, or from an early confirmation (`Link.live_from`). So the
paper run is renewed in the same slot (`Link.renewal_from`). -/

namespace Consensus.Layers.Optimistic

open Chain TodayCalls

theorem nodesRecover {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} :
    NodesRecover V B k c := by
  intro committee x r finals g H a hk hc hx hf ha hq few hfew hren
  obtain ⟨runs, ref, sub⟩ := quickNodesRun V B k c committee x r finals hk hc hx hf ha hq
  obtain ⟨j, N, hN⟩ := Link.renewal_from hf hk hc runs.tied.grows hren.raised
  have S : Setting k c g H committee x.rank r.paper x.record x.justified r.knows r.honest
      (writes r) := by
    refine ⟨runs, given_from runs (fun s => by have := ha.many s; omega) few, hfew,
      fun s hs v hv i h1 h2 => (hren.stayed s hs v (hv.resolve_right fun h =>
        absurd h.1 (by decide)) i h1 h2).imp_right fun h => ⟨rfl, h⟩, fun v b hb => hren.old v b ?_⟩
    change b ∈ (r.at v (4 * g + 2)).known.chains at hb
    rwa [show r.at v (4 * g + 2) = r.state v (4 * g + 2) from
      ite_eq_right fun h => absurd h.1 (by omega)] at hb
  obtain ⟨⟨safe, live, final⟩, qs, ql⟩ := S.recovered hN hren.good
  exact ⟨ref.safe safe, ref.live live, quickSafe ref qs, quickLive ref ql, fun v s C hs hC n hn u =>
    final_down sub (final v s C (ref.settled hs) ((ref.confirms ..).1 hC) n (ref.goodFrom hn) u)⟩

end Consensus.Layers.Optimistic
end
