module
public import ConsensusLeanLayers.Optimistic.NodesBacked
public import ConsensusLeanLayers.Optimistic.NodesRecovery
import ConsensusLeanLayers.Check.NodesPaper
import ConsensusLeanLayers.Check.NodesRead
import ConsensusLeanLayers.Check.QuickRecovery
import ConsensusLeanLayers.Optimistic.NodesGlue

public section

/-! # Recovery of nodes that confirm early: the proof

A run of nodes gives a run on paper (`quickNodesRun`). A lock that a node holds at some moment comes
from one that it held on paper by then, or from an early confirmation (`Link.live_from`). So the
paper run is renewed in the same slot (`Link.renewed_paper`). -/

namespace Consensus.Layers.Optimistic

open Chain Finality TodayCalls

/-- **`NodesRecover` for any quorum rule.** -/
theorem nodesRecover_of {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}
    {committee : Nat → Set V} {x : Text V B} {r : TodayCalls.Run (nodes k c committee x)}
    {finals : V → Nat → Set (Nat × B)} {honest : (time : Nat) → Set V} {enough : B → Set V → Prop}
    {g H a : Nat} (hk : 2 ≤ k) (hc : 2 ≤ c) (hx : x.Valid enough) (hf : r.Follows)
    (ha : Assumed r committee finals enough) (hb : NodesBacked r committee honest enough)
    (few : ∀ s ≥ g, 2 * (r.others s).ncard < (committee s).ncard)
    (hs : x.record.Sole x.justified enough) (hren : NodesRenewed r g H a) :
    NodesRecovered r a := by
  obtain ⟨R, ref, sub⟩ := quickNodesRun V B k c committee x r finals _ _ hk hc hx hf ha hb
  obtain ⟨S, j, N, hN⟩ := Link.renewed_paper hk hc hx hf ha hb few hs hren
  obtain ⟨⟨safe, live, final⟩, qs, ql⟩ := S.recovered hN R.quick hren.good
  exact ⟨ref.safe safe, ref.live live, quickSafe ref qs, quickLive ref ql, fun v s C hs hC n hn u =>
    final_down sub (final v s C (ref.settled hs) ((ref.confirms ..).1 hC) n (ref.goodFrom hn) u)⟩

theorem nodesRecover {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} :
    NodesRecover V B k c := fun _ _ _ _ _ _ _ hk hc hx hf ha hq few hfew hren =>
  nodesRecover_of hk hc hx hf ha (ha.backed hx hf hq) few (hx.rules.sole hfew) hren

end Consensus.Layers.Optimistic
end
