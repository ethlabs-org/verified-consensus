module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G5

@[expose] public section

/-! # G5: what is left to prove -/

namespace Consensus.Slate.G5

open Consensus.Slate.Finality

variable (V B : Type) [PartialOrder B] (sets : B → List (Stake V))

/-- In a common set, two thirds of the weight twice share a third of the weight (`QuorumLaws`). -/
def Crossed : Prop := ∀ f : Record V B, Shares V B sets f → QuorumLaws (changing sets) f

end Consensus.Slate.G5

end
