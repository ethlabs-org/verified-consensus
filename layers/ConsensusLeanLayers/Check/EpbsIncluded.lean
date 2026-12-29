module
public import ConsensusLeanLayers.Check.EpbsOutput

public section

/-! # What gets a block or a payload included in today's ePBS, once the chain is renewed

Not part of the design and not measured. `Included` says what a slot in which all vote for a place
gives to users: they show it once the slot is counted, and earlier if three quarters of the
committee vote. `EpbsIncludes` uses it for the engine. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbsQuick
open Chain Epbs Finality Framed TodayEpbs Optimistic

variable {V B T : Type} [Finite V] [PartialOrder B] [OrderBot B] [Preorder T] {onPayload : B → Prop}

/-- **What the votes of a slot give**, from slot `a` on. -/
structure Included (size : Nat → Set V → Nat) (committee : Nat → Set V) (r : Run V (Place onPayload)) (q : Quick V (Place onPayload)) (o : Outcome V (Place onPayload)) (M : Moments V (Place onPayload) T) (d : Display V (Place onPayload) T) (a : Nat) : Prop where
  /-- All vote for the block of a sole honest proposer. -/
  led : ∀ s p Q, o.Settled 1 a s → o.onlyLeader s p Q → ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block
  /-- What all vote for, every reader shows once the slot is counted. -/
  voted : ∀ n C, o.Settled 1 a n → o.AllVoteFor n C → ∀ v m, n < slotAt (M.time m) → d.reads v m → o.Settled 1 a (slotAt (M.time m)) → d.Shows v m C
  /-- If three quarters of the committee vote for it, it is confirmed early, unless it was voted for a slot before. -/
  early : ∀ s C, a < s → o.Settled 1 a s → o.onTime (s + 1) → o.AllVoteFor (s + 1) C → 3 * size (s + 1) (committee (s + 1)) ≤ 4 * size (s + 1) (r.voters (s + 1) ∩ committee (s + 1)) →
    ∀ v ∈ r.awake s, v ∈ r.up (s + 1) 2 → (∃ x ∈ r.voters s, C ≤ r.vote s x) ∨ q.Shows v (s + 1) C
  /-- And what a node confirms early, it shows from that moment on. -/
  shows : ∀ v m w C, a < slotAt (M.time m) → o.Settled 1 a (slotAt (M.time m)) → d.reads v m → M.early q v m (slotAt (M.time m) + 1) w → C ≤ w.block → d.Shows v m C

/-- **All of it holds after a renewal.** -/
theorem included {k c : Nat} {committee : Nat → Set V} {slot rank : B → Nat} {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
    {K : V → Nat → Known (Place onPayload)} {honest : Set V} {q : Quick V (Place onPayload)} {M : Moments V (Place onPayload) T} {head : V → T → Place onPayload} {g H a : Nat} (R : Runs k c committee slot rank r W f justified K honest q)
    (some : ∀ s, (committee s).Nonempty) (few : Today.FewOthers committee r g) (off : 3 * {v | f.Offends v}.ncard < Nat.card V) :
    let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r W q
    let o := heeding (q.outcome G r) r W
    Optimistic.Renewed f G q r g H a o → Asks k c committee slot rank r W f justified K q M head → Included G.size committee r q o M (M.display q r G head) a := by
  intro G o hren A
  have := works R
  obtain ⟨j, N, hN⟩ := renewal hren
  have S := setting_renewed R some few off hren
  have D := moments_viewed A.toFit S hN hren.good (led R A S.given)
  have gd : ∀ {n}, o.Settled 1 a n → ∀ i, g ≤ i → i ≤ n → o.good i := fun hn i h1 h2 => (Nat.le_total i a).elim (hren.good i h1) fun h => hn.1 i h h2
  refine ⟨fun s p Q hs hl w hw => ?_, fun n C hn hC v m h1 hv hj => ?_, fun s C has hs hon hC hq v hv hv2 => ?_, fun v m w C h1 hj hv hw hC => ?_⟩
  · exact (works R).leader s (S.round hN hs.2.1 (gd hs)).common p Q hl w hw
  · exact D.shows_voted hn hC h1 hv hj
  · exact (S.round hN hs.2.1 (gd hs)).fast_of R.quick hC hon hq hv hv2 (S.held_car hN has (gd hs) (S.given.chain.before s 4 6 (by omega) hv))
  · exact D.atWrite hj h1 hv hw (Or.inr rfl) hC

end Consensus.Layers.TodayEpbsQuick

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.TodayEpbsQuick.included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.included
end
