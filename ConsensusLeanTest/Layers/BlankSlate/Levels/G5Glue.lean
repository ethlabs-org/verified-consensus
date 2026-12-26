module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G5Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Finality.Glue

public section

/-! # G5: the obligation is enough -/

namespace Consensus.Slate.G5

open Consensus.Slate.Finality

variable {V B : Type} [PartialOrder B] {sets : B → List (Stake V)}

theorem accountable (hq : Crossed V B sets) : Accountable V B sets := fun f hf hs =>
  Finality.accountable (hq f hs) hf

end Consensus.Slate.G5

end
