module
public import ConsensusLeanLayers.Combined.TodayCallsBacked
public import ConsensusLeanLayers.Combined.TodayCallsRecovery
public import ConsensusLeanLayers.Combined.TodayRecovery
import ConsensusLeanLayers.Check.TodayCallsStep
import ConsensusLeanLayers.Check.TodayRecovery
import ConsensusLeanLayers.Framed.Glue

public section

/-! # Recovery of today's Goldilocks, as nodes run it: the proof

A renewed run of nodes gives a renewed run on paper (`NodesRun`), maybe in an earlier slot: a lock
that a node holds lies below a lock of the paper level, of this time or before (`holds_lock`). That
slot is not before `g`, since no block was above height `H` then. So the slots between are good, and
the paper level's recovery (`Today.recovers`) reaches slot `a`. -/

namespace Consensus.Layers.TodayCalls

open Chain

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}

/-- **A renewed run of nodes is renewed on paper**, maybe earlier. -/
theorem renewed_paper {committee : Nat → Set V} {x : Text V B}
    {r : Run (goldilocks k c committee x)} {g H a : Nat} (hk : 2 ≤ k) (hc : 2 ≤ c)
    {enough : B → Set V → Prop} (hx : x.Valid enough)
    (hf : r.Follows) {honest : Nat → Set V} (hq : r.Backed honest enough)
    (hmem : ∀ s, r.voters s ∪ r.others s ⊆ committee s)
    (hfew : x.record.Binds) (hren : r.Renewed g H a) :
    ∃ a', g ≤ a' ∧ a' ≤ a ∧ Today.Renewed x.record (Today.goldilocks k c committee x.rank
      (fun v t => (r.knows v t).limits x.record) r.paper.domain) r.paper g H a' := by
  obtain ⟨runs, -, -⟩ := nodesRun V B k c committee x r _ _ hk hc hx hf hq
  have stayed : ∀ s, (∀ i, g ≤ i → i < s → r.outcome.good i) → ∀ v ∈ r.paper.up s 4,
      ∀ i, g ≤ i → i < s → i ≤ a → v ∈ r.paper.up i 5 := fun s hs v hv i h1 h2 h3 =>
    (hren.stayed s hs v (hv.resolve_right fun h => absurd h.1 (by decide)) i h1 h2 h3).imp_right
      fun h => ⟨rfl, h⟩
  have old : ∀ v, ∀ b ∈ r.paper.has v (4 * g + 2), x.record.height b ≤ H := by
    intro v b hb
    refine hren.old v b ?_
    change b ∈ (r.at v (4 * g + 2)).known.chains at hb
    rwa [show r.at v (4 * g + 2) = r.state v (4 * g + 2) from
      ite_eq_right fun h => absurd h.1 (by omega)] at hb
  obtain ⟨v, t, ht, i, L, ⟨j, hj, hl⟩, hH⟩ := hren.raised
  obtain ⟨L₀, h4, h5, h6⟩ := low_within (r := r) v t i (j, L) hj
  obtain ⟨t', h7, -, h8, X, hX, h9⟩ := holds_lock hf hk hc (u := v) (t := t) (L := L₀)
    ⟨j, h4, h6 ▸ hl⟩
  have hXH : H < x.record.height X := hH.trans_le (hx.grows _ _ (h5.trans h9))
  obtain ⟨j₀, h10, -, hT⟩ := Today.written_of (Or.inl hX)
  have S : Today.Setting k c g H committee x.rank r.paper x.record x.justified r.knows _ :=
    ⟨runs, hmem, hfew, fun s hs v hv i h1 h2 => (Nat.lt_or_ge a i).elim
      (fun h => .inr ⟨j₀, by omega, X, hXH, hT⟩) fun h => .inl (stayed s hs v hv i h1 h2 h), old⟩
  have hg := S.age hXH hT.found
  exact ⟨(t' - 2) / 4, by omega, by omega, ⟨fun s hs v hv i h1 h2 =>
    (Nat.lt_or_ge a i).elim (fun h => .inr (by omega)) fun h =>
      .inl (stayed s hs v hv i h1 h2 h), old⟩, fun i h1 h2 => hren.good i h1 (by omega),
    v, X, hX, hXH⟩

/-- **It recovers**, for any quorum rule (`Recovers`). -/
theorem recovers_of {committee : Nat → Set V} {x : Text V B}
    {r : Run (goldilocks k c committee x)} {g H a : Nat} (hk : 2 ≤ k) (hc : 2 ≤ c)
    {enough : B → Set V → Prop} (hx : x.Valid enough) (hf : r.Follows) {honest : Nat → Set V}
    (hq : r.Backed honest enough) (hmem : ∀ s, r.voters s ∪ r.others s ⊆ committee s)
    (hfew : x.record.Binds) (hren : r.Renewed g H a) : r.Recovered a := by
  obtain ⟨runs, ref, sub⟩ := nodesRun V B k c committee x r _ _ hk hc hx hf hq
  have at_eq : ∀ v t, t % 4 ≠ 1 → r.at v t = r.state v t := fun v t h =>
    ite_eq_right fun h' => h h'.1
  obtain ⟨a', hg, ha, hren'⟩ := renewed_paper hk hc hx hf hq hmem hfew hren
  obtain ⟨safe, live, final⟩ := Today.backedRecovers committee x.rank r.paper x.record x.justified
    r.knows enough g H a' runs hmem hfew hren'
  have good : ∀ {n}, r.outcome.GoodFrom a n → r.outcome.GoodFrom a' n := fun hn i h1 h2 =>
    (Nat.le_total i a).elim (hren.good i (by omega)) fun h => hn i h h2
  have settled : ∀ {s}, r.outcome.Settled 1 a s → r.outcome.Settled 1 a' s := fun hs =>
    ⟨good hs.1, by have := hs.2.1; omega, .inr (by have := hs.2.1; omega)⟩
  have safe := ref.safe safe
  have live := ref.live live
  refine ⟨fun s v C hs hC => ?_, fun s p Q hs => live s p Q (settled hs), ?_⟩
  · obtain ⟨h1, h2, h3⟩ := safe s v C (settled hs) hC
    exact ⟨fun s' h h' => h1 s' h (settled h'), fun s' h h' => h2 s' h (settled h'),
      fun s' v' C' h' => h3 s' v' C' (settled h')⟩
  · intro v s C hs hC n hn u t ht b hb p hp
    have key := final v s C (ref.settled (settled hs)) ((ref.confirms ..).1 hC) n
      (ref.goodFrom (good hn)) u
    -- a voter is read when it votes, so read it a delay later
    by_cases h1 : t % 4 = 1
    · exact key (t + 1) (by omega) b (sub u t hb) p hp
    · refine key t ht b ?_ p hp
      change b ∈ (r.at u t).known.chains
      rwa [at_eq _ _ h1]

theorem recovers : Recovers V B k c := fun _ _ _ _ _ _ hk hc hx hf hq hmem hfew hren =>
  recovers_of hk hc hx hf (hf.backed hx hq) hmem (hx.rules.binds hfew) hren

end Consensus.Layers.TodayCalls

set_option linter.style.whitespace false

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.TodayCalls.recovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.TodayCalls.recovers
end
