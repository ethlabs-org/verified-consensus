module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Params
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Block

public section

/-! # Goldilocks: tree mathematics, digests and slot arithmetic (proof-side claims)

Transcribed from `specs/goldilocks/tex/goldilocks-claims.tex`, the
generic nodes of the Common module: F.2 (tree mathematics: inside a coherent set of blocks,
ancestry is a partial order, the ancestors of a block form a chain, and two blocks with a
common ancestor have a deepest one) and F.3 (digests: two well-rooted blocks whose contents
do not collide, with one root and one proposer, are equal), plus the defining property of
`Params.slotOf`. F.5 (schema), the first-violating-position induction, is Mathlib's
`WellFounded.induction`, cited where it is used; it needs no statement here. That an FG tree is
coherent (F.2 at a node) is an FG store statement.

These claims are proved in `StatementsBundle`; they are outside the trusted surface.
Characterizing lemmas expose their propositions without exporting definition bodies. -/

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
