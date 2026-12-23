module
public import ConsensusLean.Spec.Model.System
public import ConsensusLean.Spec.Blocks.Progress

@[expose] public section

/-! # Slot leaders of a protocol family (L1)

What leader-based progress reads of a protocol: a slot grid and, for each slot, the role that
proposes in it. -/

namespace Consensus.Model

open Blocks

/-- Who leads, and whose participation counts: a slot grid, the role that proposes in each slot, and
the role whose members the regimes watch at each time (`none`: every validator). -/
structure Leaders {O : OutputSchema} (F : ProtocolFamily O) where
  grid : Public → TimeGrid
  role : (pub : Public) → Slot → (F pub).Role
  committee : (pub : Public) → Time → Option (F pub).Role

end Consensus.Model

end
