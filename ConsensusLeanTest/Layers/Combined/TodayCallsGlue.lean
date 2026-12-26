module
public import ConsensusLeanTest.Layers.Combined.TodayCallsStep

public section

/-! # The claims of today's Goldilocks on paper carry down to the nodes -/

namespace Consensus.Layers.TodayCalls

open Chain

theorem claims (h : NodesRun) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}
    (paper : Today.Claims V B k c) : Claims V B k c := by
  intro committee x r hk hc hx hr hq few
  obtain ⟨h1, h2, h3⟩ := h V B k c committee x r hk hc hx hr hq
  have g := paper _ _ _ _ _ _ _ h1
  refine ⟨h2.safe g.safe, h2.live g.live, fun hf => ⟨h2.survives (g.survives hf), ?_⟩,
    fun ho fin v s => h2.hasHead v s (g.heads ho fin v s)⟩
  intro m e v s C O hs hC n hn u t ht b hb p hp
  have O' : (r.paper.outcome _).Outage k k m e := ⟨fun i hi => h2.good i (O.before i hi),
    h2.onTime m O.last, O.short, O.binds, h2.voters ▸ h2.awake ▸ O.stayed⟩
  have key : ∀ t ≤ 4 * n + 10, ∀ b ∈ r.paper.has u t, ∀ p, x.record.final b = some p →
      OneChain C p.2 := g.final hf m e v s C O' hs ((h2.confirms ..).1 hC) n (h2.goodFrom hn) u
  -- a voter is read when it votes, so read it a delay later
  by_cases h1 : t % 4 = 1
  · exact key (t + 1) (by omega) b (h3 u t hb) p hp
  · refine key t ht b ?_ p hp
    change b ∈ (r.at u t).known.chains
    rwa [show r.at u t = r.state u t from ite_eq_right fun h => h1 h.1]

end Consensus.Layers.TodayCalls
end
