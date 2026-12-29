module
public import ConsensusLeanLayers.Check.ResetFrames

public section

/-! # Before the renewal no chain is above height `H + 1`

Not part of the design and not measured.

A chain leaves a height only with enough votes for a block of this height, and before a node has
such a chain somebody held a lock on that block or had a root above it (`Framed.Backed`). So while
nobody holds a lock on a block above height `H`, no chain leaves height `H + 1`: the frame has four
values and no more. This is the fourth premise of `Check/ResetCount.stays_in_one`.

`locked` is what a level takes for holding a lock when a validator signs. The level says that
nobody is `locked` above `H` while the chain is not renewed. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Today
open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B] {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B}
  {locked : V → Nat → B → Prop} {enough : B → Set V → Prop} {H z : Nat}

/-- **No chain is above height `H + 1`**, while nobody is locked on a block above height `H`. -/
theorem low_of_unlocked (tied : Backed f justified K locked r enough) (rules : f.Rules enough) (binds : f.Binds) (hH : f.height ⊥ ≤ H)
    (hl : ∀ w t T, t < z → locked w t T → f.height T ≤ H) : ∀ t ≤ z, ∀ w, ∀ b ∈ r.has w t, f.height b ≤ H + 1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht w b hb
  by_contra hh
  obtain ⟨T, hT, hq⟩ := rules.left (justified := justified) (b := b) (h := H + 1) (by omega) (by omega)
  obtain ⟨t', h1, y, h2 | h2⟩ := tied.backed w t b hb _ hq
  · have := hl y t' T (by omega) h2
    omega
  · have h3 : f.height T ≤ f.height (K y t').root := tied.grows _ _ h2
    rcases tied.root y t' with h0 | ⟨c, hc, e, he⟩
    · rw [h0] at h3
      omega
    · have h4 := (rules.finalize c e _ he).2.1
      have h5 := (binds c c e _ he h4).2
      have := ih t' h1 (by omega) y c hc
      omega

/-- So no node is at level `2 H + 4`. -/
theorem not_level_of_low {s : Nat} (low : ∀ v ∈ r.up s 4, ∀ b ∈ r.has v (4 * s + 4), f.height b ≤ H + 1) (some : (r.up s 4).Nonempty) :
    ¬ Level r f justified (2 * H + 4) s := fun h => by
  obtain ⟨v, hv⟩ := some
  rcases h v hv with ⟨b, hb, h1⟩ | ⟨h0, -⟩
  · have := low v hv b hb
    omega
  · omega

end Consensus.Layers.Today
end
