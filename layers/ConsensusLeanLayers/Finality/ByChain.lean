module
public import ConsensusLeanLayers.Finality.Gadget

@[expose] public section

/-! # A quorum rule that a chain gives

`Record.Rules` asks when votes for a block are enough. If chains give the rule, and can change it,
the chain that counts the votes decides. It can be above the block that is voted on: votes to leave
a height can come many blocks later, and votes to finalize a block come after the chain has left its
height. So votes are enough for a block if they are for some chain above it, and if this block is
the first of its height. -/

namespace Consensus.Layers.Finality.Record

variable {V B : Type} [PartialOrder B] {f : Record V B}

/-- **Votes are enough for `T` if some chain above takes them.** `tested a` says which votes the
next block of chain `a` takes for enough. -/
def byChain (f : Record V B) (tested : B → Set V → Prop) (T : B) (S : Set V) : Prop :=
  (∀ a < T, f.height a < f.height T) ∧ ∃ a, T ≤ a ∧ tested a S

/-- A rule that takes more votes for enough. -/
theorem Rules.weaker {enough enough' : B → Set V → Prop} (hf : f.Rules enough)
    (h : ∀ T S, enough T S → enough' T S) : f.Rules enough' :=
  ⟨hf.tree, fun b i h1 h2 => (hf.leave b i h1 h2).imp fun _ h3 => ⟨h3.1, h3.2.1, h _ _ h3.2.2⟩,
    fun b i T hT => (hf.finalize b i T hT).imp id fun h1 => ⟨h1.1, h1.2.1, h _ _ h1.2.2.1,
      h _ _ h1.2.2.2⟩⟩

end Consensus.Layers.Finality.Record
end
