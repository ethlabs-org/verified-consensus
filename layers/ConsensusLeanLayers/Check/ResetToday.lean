module
public import ConsensusLeanLayers.Check.ResetRound
public import ConsensusLeanLayers.Check.ResetLow
public import ConsensusLeanLayers.Check.ResetCount
public import ConsensusLeanLayers.Combined.TodayReset

public section

/-! # What one stretch gives to the reset

Not part of the design and not measured.

`Check/ResetQuick` joins the count (`Check/ResetCount.reset_count`), the frame (`Check/ResetFrames`)
and the bound on heights (`Check/ResetLow`). What is left for a level are the fields of `Stretches`,
for a stretch from slot `s` to slot `s'` in which every node that is up is at level `x` at the start
and one is not above it at the end:

* `near`: a sole leader's block is at the greatest height that the leader knows or one behind, and
  above the pair that the leader knows as justified. From the head rule and `Settling.lifts`.
* `climbs`: the block of a sole leader a timeout after another is one height up. This is
  `FrameGround.leaves`, once all later votes of the stretch extend the first leader's block.
* `locks`: a sole leader's block above height `H` gets a lock two slots later.

Leaders count from `settleSlots k` slots into a stretch, so the settling is one definition, and one
lemma of the level uses it. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Today
open Chain Finality Framed

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]

/-- **What a level gives for a stretch in which the frame stays.** `holds v a` are the blocks on which node `v` holds a lock in slot `a`. -/
structure Stretches (o : Outcome V B) (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (holds : V → Nat → Set B) (g H k T n : Nat) : Prop where
  near : ∀ x s s', g + k + 1 ≤ s → s' ≤ n → Level r f justified x s → ¬ Level r f justified (x + 1) s' → ∀ i, s + k ≤ i → i + 2 ≤ s' →
    ∀ p Q, o.onlyLeader i p Q → (x + 1) / 2 ≤ f.height Q.block + 1
  climbs : ∀ x s s', g + k + 1 ≤ s → s' ≤ n → Level r f justified x s → ¬ Level r f justified (x + 1) s' → ∀ i, s + k ≤ i → ∀ p Q, o.onlyLeader i p Q →
    ∀ i', i + T ≤ i' → i' + 2 ≤ s' → ∀ p' Q', o.onlyLeader i' p' Q' → f.height Q.block < f.height Q'.block
  locks : ∀ x s s', g + k + 1 ≤ s → s' ≤ n → Level r f justified x s → ¬ Level r f justified (x + 1) s' → ∀ i, s + k ≤ i → i + 2 ≤ s' →
    ∀ p Q, o.onlyLeader i p Q → H < f.height Q.block → ∃ v, ∃ Y ∈ holds v (i + 2), H < f.height Y

end Consensus.Layers.Today
end
