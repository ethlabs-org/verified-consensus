module
public import ConsensusLean.Spec.Model.Evidence
public import ConsensusLean.Spec.Blocks.Progress

@[expose] public section

/-! # Slot leaders of a protocol family (L1)

What leader-based progress reads of a protocol: a slot grid and, for each slot, the role that
proposes in it. -/

namespace Consensus.Model

open Blocks

/-- Who leads: a slot grid, and the role that proposes in each slot. -/
structure Leaders {O : OutputSchema} (F : ProtocolFamily O) where
  grid : Public → TimeGrid
  role : (pub : Public) → Slot → (F pub).Role

end Consensus.Model

end
