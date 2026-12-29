module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Params
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Block

public section

/-! # Goldilocks: slot arithmetic

`SlotOfSpec` is the defining property of `Params.slotOf`: from time `0` on, the slot of a time
starts at or before it, and the next slot starts after it. It is proved in `StatementsBundle`, and
is outside the trusted surface. -/

namespace Consensus.Goldilocks

/-- **The slot of a time.** From time `0` on, `slot(t)` is the slot whose start is at or
before `t` and whose successor starts after `t`. -/
def SlotOfSpec : Prop :=
  ∀ (P : Params) (t : Time), 0 ≤ t →
    P.slotTime (P.slotOf t) ≤ t ∧ t < P.slotTime (P.slotOf t + 1)

theorem slotOfSpec_iff : SlotOfSpec ↔
    ∀ (P : Params) (t : Time), 0 ≤ t →
      P.slotTime (P.slotOf t) ≤ t ∧ t < P.slotTime (P.slotOf t + 1) := by rfl

end Consensus.Goldilocks

end
