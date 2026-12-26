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
paper run is renewed in the same slot (`Link.renewed_paper`). -/

namespace Consensus.Layers.Optimistic

open Chain TodayCalls

theorem nodesRecover {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} :
    NodesRecover V B k c := by
  intro committee x r finals g H a hk hc hx hf ha hq few hfew hren
  obtain ⟨-, ref, sub⟩ := quickNodesRun V B k c committee x r finals hk hc hx hf ha hq
  obtain ⟨S, j, N, hN⟩ := Link.renewed_paper hk hc hx hf ha hq few hfew hren
  obtain ⟨⟨safe, live, final⟩, qs, ql⟩ := S.recovered hN hren.good
  exact ⟨ref.safe safe, ref.live live, quickSafe ref qs, quickLive ref ql, fun v s C hs hC n hn u =>
    final_down sub (final v s C (ref.settled hs) ((ref.confirms ..).1 hC) n (ref.goodFrom hn) u)⟩

end Consensus.Layers.Optimistic
end
