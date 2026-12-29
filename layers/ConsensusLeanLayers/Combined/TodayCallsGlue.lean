module
public import ConsensusLeanLayers.Combined.TodayCallsStep

public section

/-! # The claims of today's Goldilocks on paper carry down to the nodes -/

namespace Consensus.Layers.TodayCalls

open Chain

/-- **`Claims` for any quorum rule.** That there is a head needs that finality does not rule itself
out. -/
theorem claims_of (h : NodesRun) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}
    (paper : Today.BackedClaims V B k c) {committee : Nat → Set V} {x : Text V B}
    {r : Run (goldilocks k c committee x)} {honest : (time : Nat) → Set V}
    {enough : B → Set V → Prop} (hk : 2 ≤ k) (hc : 2 ≤ c) (hx : x.Valid enough) (hr : r.Follows)
    (hb : r.Backed honest enough) :
    let few := Chain.FewOthers (fun _ A => A.ncard) committee r.others
    r.outcome.Safe k 0 ∧ r.outcome.Live k 0 ∧
      (few → r.outcome.Survives k k ∧ r.FinalStays k) ∧
        (x.record.Binds → (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) →
          ∀ v s, r.outcome.hasHead v s) := by
  intro few
  obtain ⟨h1, h2, h3⟩ := h V B k c committee x r _ _ hk hc hx hr hb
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
