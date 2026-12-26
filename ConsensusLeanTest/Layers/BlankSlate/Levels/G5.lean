module
public import ConsensusLeanTest.Layers.BlankSlate.Finality.Changing

@[expose] public section

/-! # G5. Finality with a changing validator set

Enough to show that it fits: the rules of finality with another choice of quorums, in which the
sets that decide a vote depend on the chain. Nothing of the fixed set is read or changed.

Accountable safety needs a named condition: where one chain finalized at a height that the other
has left, the two chains count with a common set. A protocol has to show that its way of changing
the set keeps it. Not modelled: how the sets follow from the requests in the chain. -/

namespace Consensus.Slate.G5

open Consensus.Slate.Finality Consensus.Slate.Carry

variable (V B : Type) [PartialOrder B] (sets : B → List (Stake V))

/-- **The named condition**: two chains of which one finalized at a height that the other has left
count with a common set. -/
def Shares (f : Record V B) : Prop := ∀ b b' h T, f.final b = some (h, T) → h < f.height b' →
  ∃ w, w ∈ sets b ∧ w ∈ sets b'

/-- **Accountable safety**: a third of the weight of a set that decides on one of the two chains
has committed the offence. -/
def Accountable : Prop := ∀ f : Record V B, f.Rules (changing sets) → Shares V B sets f →
  f.Accountable (changing sets)

end Consensus.Slate.G5

end
