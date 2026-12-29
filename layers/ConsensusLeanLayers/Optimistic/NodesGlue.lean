module
public import ConsensusLeanLayers.Optimistic.NodesStep
import ConsensusLeanLayers.Check.Backed

public section

/-! # The claims about optimistic confirmation carry down to the nodes -/

namespace Consensus.Layers.Optimistic

open Chain Finality TodayCalls

section
variable {V B : Type} [PartialOrder B] {o o' : Outcome V B} {q : Quick V B} {life g : Nat}

/-- What is shown early stays safe. -/
theorem quickSafe (h : o.Refines o') (hs : q.Safe o' life g) : q.Safe o life g := by
  intro s v C ht hC
  obtain ⟨a1, a2, a3⟩ := hs s v C (h.settled ht) hC
  exact ⟨fun i hi ht => h.all.1 (a1 i hi (h.settled ht)), fun i hi ht w hw =>
    (h.confirms ..).2 (a2 i hi (h.settled ht) w (h.awake ▸ hw)), fun i w D ht hD =>
      a3 i w D (h.settled ht) (hD.imp_left (h.confirms ..).1)⟩

/-- And fast. -/
theorem quickLive {size : Nat → Set V → Nat} {committee : Nat → Set V} (h : o.Refines o')
    (hl : q.Live size committee o' life g) : q.Live size committee o life g := by
  intro s p Q hs ht ho hv w hw hw'
  exact hl s p Q (h.settled hs) (h.onTime _ ht)
    (h.onlyLeader s p Q (hs.1 s hs.2.1 le_rfl) ho) (h.voters ▸ hv) w (h.awake ▸ hw)
    (h.awake ▸ hw')
end

/-- What nodes have later, the chain has, at the next delay at the latest. -/
theorem final_down {V B : Type} [PartialOrder B] [OrderBot B] {P : TodayCalls.Parts V B}
    {r : TodayCalls.Run P}
    (h : ∀ v t, (r.state v t).known.chains ⊆ r.paper.has v (t + 1)) {u : V} {n : Nat}
    {good : B → Prop} (key : ∀ t ≤ 4 * n + 10, ∀ b ∈ r.paper.has u t, good b) :
    ∀ t ≤ 4 * n + 10, ∀ b ∈ (r.state u t).known.chains, good b := by
  intro t ht b hb
  -- a voter is read when it votes, so read it a delay later
  by_cases h1 : t % 4 = 1
  · exact key (t + 1) (by omega) b (h u t hb)
  · refine key t ht b ?_
    change b ∈ (r.at u t).known.chains
    rwa [show r.at u t = r.state u t from ite_eq_right fun h => h1 h.1]

/-- **`NodeClaims` for any quorum rule.** That there is a head needs that finality does not rule
itself out. -/
theorem nodeClaims_of (h : QuickNodesRun) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {k c : Nat} (paper : Claims V B k c) {committee : Nat → Set V} {x : Text V B}
    {r : TodayCalls.Run (nodes k c committee x)} {finals : V → Nat → Set (Nat × B)}
    {honest : (time : Nat) → Set V} {enough : B → Set V → Prop} (hk : 2 ≤ k) (hc : 2 ≤ c)
    (hx : x.Valid enough) (hr : r.Follows) (ha : Assumed r committee finals enough)
    (hb : NodesBacked r committee honest enough)
    (few : Chain.FewOthers (fun _ A => A.ncard) committee r.others) :
    let o := outcome r
    let q := writes r
    o.Safe k 0 ∧ o.Live k 0 ∧ o.Survives k k ∧ FinalStays r k ∧
      q.Safe o k 0 ∧ q.Live (fun _ A => A.ncard) committee o k 0 ∧ q.Survives o k k ∧
        (x.record.Sole x.justified enough →
          (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → ∀ v s, o.hasHead v s) := by
  intro o q
  have : Nonempty V := (Set.nonempty_of_ncard_ne_zero (ha.peopled 0).ne').to_type
  obtain ⟨h1, h2, h3⟩ := h V B k c committee x r finals _ _ hk hc hx hr ha hb
  obtain ⟨g, s, l, v⟩ := paper _ _ _ _ _ _ _ _ h1.toRuns few
  have out {m e : Nat} (O : o.Outage k k m e) : ((writes r).outcome _ r.paper).Outage k k m e :=
    ⟨fun i hi => h2.good i (O.before i hi), h2.onTime m O.last, O.short, O.binds,
      h2.voters ▸ h2.awake ▸ O.stayed⟩
  refine ⟨h2.safe g.safe, h2.live g.live, h2.survives (g.survives trivial), ?_, quickSafe h2 s,
    quickLive h2 l, ?_, fun ho fin v s => h2.hasHead v s (g.heads ho.byAll fin v s)⟩
  · exact fun m e v s C O hs hC n hn u => final_down h3
      (g.final trivial m e v s C (out O) hs ((h2.confirms ..).1 hC) n (h2.goodFrom hn) u)
  · exact fun m e v' s' C O hs hC i hi hg => v m e v' s' C (out O) hs ((h2.confirms ..).1 hC) i hi
      fun j hj hj' => h2.good j (hg j hj hj')

end Consensus.Layers.Optimistic
end
