module
public import ConsensusLeanTest.Layers.Steps.Chain.Votes
public import Mathlib.Order.Cover

@[expose] public section

/-! # Blocks whose payload may be missing

In ePBS a builder sends the payload of a block later than the block, or never. A block says whether
it builds on the payload of its parent. So nodes agree on *places*: a block, or a block with its
payload. A block that does not build on its parent's payload conflicts with that payload, and
extends the bare parent. -/

namespace Consensus.Layers.Steps.Epbs

open Chain

variable {B : Type} [PartialOrder B] {onPayload : B → Prop}

/-- A place on a chain: a block, bare or with its payload. `onPayload b` says that `b` builds on the
payload of its parent. -/
structure Place (onPayload : B → Prop) where
  block : B
  paid : Bool

/-- `x` is below `y`: the same block, with no payload lost, or a later block. If `x` has its
payload, the next block after `x` must build on it. -/
instance : PartialOrder (Place onPayload) where
  le x y := (x.block = y.block ∧ (x.paid = true → y.paid = true)) ∨
    (x.block < y.block ∧ (x.paid = true → ∃ c, x.block ⋖ c ∧ c ≤ y.block ∧ onPayload c))
  le_refl x := Or.inl ⟨rfl, id⟩
  le_trans := by
    rintro ⟨a, p⟩ ⟨b, q⟩ ⟨c, t⟩ (⟨h, h'⟩ | ⟨h, h'⟩) (⟨i, i'⟩ | ⟨i, i'⟩) <;> simp only at h h' i i' ⊢
    · exact Or.inl ⟨h.trans i, i' ∘ h'⟩
    · subst h
      exact Or.inr ⟨i, i' ∘ h'⟩
    · subst i
      exact Or.inr ⟨h, h'⟩
    · exact Or.inr ⟨h.trans i, fun hp => let ⟨d, h1, h2, h3⟩ := h' hp; ⟨d, h1, h2.trans i.le, h3⟩⟩
  le_antisymm := by
    rintro ⟨a, p⟩ ⟨b, q⟩ (⟨h, h'⟩ | ⟨h, -⟩) (⟨i, i'⟩ | ⟨i, -⟩) <;> simp only at h i
    · subst h
      simp only at h' i'
      congr 1
      exact Bool.eq_iff_iff.2 ⟨h', i'⟩
    · exact absurd h i.ne'
    · exact absurd i h.ne'
    · exact absurd h i.asymm

instance [OrderBot B] : OrderBot (Place onPayload) where
  bot := ⟨⊥, false⟩
  bot_le x := (bot_le (a := x.block)).eq_or_lt.imp (fun h => ⟨h, by simp⟩) fun h => ⟨h, by simp⟩

end Consensus.Layers.Steps.Epbs
end
