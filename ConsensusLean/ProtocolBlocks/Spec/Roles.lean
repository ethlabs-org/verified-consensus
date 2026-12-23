module
public import ConsensusLean.ProtocolBlocks.Spec.Blocks
public import ConsensusLean.Spec.Blocks.TimeGrid
public import ConsensusLean.Spec.Model.Objects

@[expose] public section

/-! # Signing roles and duties of a protocol with slots, committees and polls

Goldilocks signs in these roles and runs these duties. The chain shapes of
`Milestones/Shape` use them too. -/

namespace Consensus.Shape

open Blocks
open Consensus.Model (Obj)

/-- Signing roles: the proposer of a slot, a committee kind at a slot, or the
poll role. -/
inductive ShapeRole (Kind : Type) where
  | proposer (s : Slot)
  | duty (s : Slot) (k : Kind)
  | poll
  deriving DecidableEq

/-- Duties: the proposal of a positive slot, a committee kind at a slot, and
the two poll duties (proposal and message) at every unit tick `t ≥ 0`, not
tied to the grid. -/
inductive ShapeDuty (Kind : Type) where
  | propose (s : Slot) (hs : 0 < s)
  | act (s : Slot) (k : Kind)
  | pollPropose (t : Nat)
  | poll (t : Nat)

/-- The wire objects of a shape. -/
abbrev ShapeObj (n : Nat) (Kind Info Body : Type) : Type :=
  Obj n (ShapeRole Kind) (Header Info) Body

end Consensus.Shape
end
