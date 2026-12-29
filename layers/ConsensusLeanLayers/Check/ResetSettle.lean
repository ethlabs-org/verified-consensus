module
public import ConsensusLeanLayers.Check.QuickRecovery

public section

/-! # The settling takes `k` slots, not `2 k`

Not part of the design and not measured.

`Outcome.Settled` waits `2 k - 2` slots after the first good slot: `k` until no lock from before
binds, and `k` more until the `k` slots of results behind a new slow lock are good ones. The second
wait is not needed for a lock to fit the others. A slow lock is written on a block that was found in
each of the last `k` slots. Every other lock in a stock was firm in one of these slots
(`stock_firm`), and what is found in a good slot is on one chain with all that is firm in it. So it
is enough that these `k` slots are good. Whether the frame stayed in them plays no part: nothing
here speaks of heights or of pairs, only of roots.

This is the argument of today's library since its warm-up went from `2 k` to `k`: a slow lock is
compared with an older lock through the results of the older lock's slot. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}
variable [works : way.Works k c committee Φ dom q r]

/-- **A new slow lock fits every lock in a stock.** Let `X` be found in each of the `k` slots up to `j`, as a block is on which a slow lock is written at the
count of slot `j`. Let these slots be good. Then `X` is on one chain with every older lock that a node has in its stock in slot
`j + 1`, whenever that lock was written and whatever nodes knew of finality then. -/
theorem slow_fits {j lo : Nat} {X : B} {v : V} {L : Lock B} (turns : ∀ i, i ≤ j → j < i + k → Turn k c committee way Φ dom q r i lo)
    (hX : ∀ i ≤ j, j < i + k → r.Found i X)
    (hL : L ∈ (Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r v (j + 1)).older) : OneChain X L.block := by
  obtain ⟨-, i, hi, hk, hf⟩ := stock_firm hL
  exact (turns i (by omega) (by omega)).solid_one (Or.inr (hX i (by omega) (by omega))) hf.solid
end

end Consensus.Layers.Optimistic
end
