module
public import ConsensusLeanTest.Layers.Optimistic.NodesStep

public section

/-! # The claims about optimistic confirmation carry down to the nodes -/

namespace Consensus.Layers.Optimistic

open Chain TodayCalls

theorem nodeClaims (h : QuickNodesRun) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {k c : Nat} (paper : Claims V B k c) : NodeClaims V B k c := by
  intro committee x r finals hk hc hx hr ha hq few o q
  obtain ⟨h1, h2, h3⟩ := h V B k c committee x r finals hk hc hx hr ha hq
  obtain ⟨g, s, v, l⟩ := paper _ _ _ _ _ _ _ _ h1 few
  have out {m e : Nat} (O : o.Outage k k m e) : ((writes r).outcome _ r.paper).Outage k k m e :=
    ⟨fun i hi => h2.good i (O.before i hi), h2.onTime m O.last, O.short, O.binds,
      h2.voters ▸ h2.awake ▸ O.stayed⟩
  refine ⟨h2.safe g.safe, h2.survives (g.survives trivial), ?_, ?_, ?_, fun ho => ⟨?_, ?_⟩⟩
  · intro m e v s C O hs hC n hn u t ht b hb p hp
    have key : ∀ t ≤ 4 * n + 10, ∀ b ∈ r.paper.has u t, ∀ p, x.record.final b = some p →
        OneChain C p.2 :=
      g.final trivial m e v s C (out O) hs ((h2.confirms ..).1 hC) n (h2.goodFrom hn) u
    -- a voter is read when it votes, so read it a delay later
    by_cases h1 : t % 4 = 1
    · exact key (t + 1) (by omega) b (h3 u t hb) p hp
    · refine key t ht b ?_ p hp
      change b ∈ (r.at u t).known.chains
      rwa [show r.at u t = r.state u t from ite_eq_right fun h => h1 h.1]
  · intro s' v' C hs hC
    obtain ⟨a1, a2, a3⟩ := s s' v' C (h2.settled hs) hC
    exact ⟨fun i hi ht => h2.all.1 (a1 i hi (h2.settled ht)), fun i hi ht w hw =>
      (h2.confirms ..).2 (a2 i hi (h2.settled ht) w (h2.awake ▸ hw)), fun i w D ht hD =>
        a3 i w D (h2.settled ht) (hD.imp_left (h2.confirms ..).1)⟩
  · exact fun m e v' s' C O hs hC i hi hg => v m e v' s' C (out O) hs ((h2.confirms ..).1 hC) i hi
      fun j hj hj' => h2.good j (hg j hj hj')
  · exact h2.guarantees (g.all ho).1
  · intro s' p Q hs ht hl hv w hw hw'
    exact l ho s' p Q (h2.settled hs) (h2.onTime _ ht)
      (h2.onlyLeader s' p Q (hs.1 s' hs.2.1 le_rfl) hl) (h2.voters ▸ hv) w (h2.awake ▸ hw)
      (h2.awake ▸ hw')

end Consensus.Layers.Optimistic
end
