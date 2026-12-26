module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1
public import Mathlib.Order.Cover
public import Mathlib.Order.WithBot

@[expose] public section

/-! # G4. ePBS: a block whose payload may be missing

Enough to show that it fits. The voting family asks of blocks only an order with a least element,
so ePBS is a choice of the type of blocks, and no rule of the family changes. What validators vote
for is a *side* of a block: the block with its payload, or without. A block says on which side of
its parent it builds (`onFull`), and the two sides of a block are different branches.

Not modelled: who decides whether a payload came in time, and the builder. -/

namespace Consensus.Slate.G4

open Consensus.Slate.Voting

variable {Blk : Type}

/-- A side of a block: with its payload, or without. -/
structure Side (Blk : Type) where
  block : Blk
  full : Bool

/-- The sides of the blocks of a tree in which each block says on which side of its parent it
builds. -/
def Sides (_onFull : Blk → Bool) := Side Blk

variable [PartialOrder Blk] (onFull : Blk → Bool)

/-- A side is below itself, and below every side of a block that descends from its block through a
child that builds on this side. -/
instance : PartialOrder (Sides onFull) where
  le a b := a = b ∨ ∃ c : Blk, a.block ⋖ c ∧ c ≤ b.block ∧ onFull c = a.full
  le_refl _ := Or.inl rfl
  le_trans a b d hab hbd := by
    rcases hab with rfl | ⟨c, hc, hcb, hx⟩
    · exact hbd
    · rcases hbd with rfl | ⟨c', hc', hcd, -⟩
      · exact Or.inr ⟨c, hc, hcb, hx⟩
      · exact Or.inr ⟨c, hc, hcb.trans (hc'.lt.le.trans hcd), hx⟩
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨c, hc, hcb, -⟩
    · rfl
    · rcases hba with rfl | ⟨c', hc', hca, -⟩
      · rfl
      · exact absurd (hc.lt.trans_le (hcb.trans (hc'.lt.le.trans hca))) (lt_irrefl _)

/-- The blocks of the voting family: the sides, and genesis below them. -/
abbrev Blocks := WithBot (Sides onFull)

/-- **Goldilocks on ePBS blocks**: G1, unchanged, on the sides of blocks. Its claims and its
obligations are those of G1 at this type of blocks. -/
def epbs (V : Type) (k : Nat) : Protocol V (Blocks onFull) := G1.paper V (Blocks onFull) k

end Consensus.Slate.G4

end
