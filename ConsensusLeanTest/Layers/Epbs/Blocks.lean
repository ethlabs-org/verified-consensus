module
public import ConsensusLeanTest.Layers.Chain.Votes
public import Mathlib.Order.Cover

@[expose] public section

/-! # Blocks whose payload may be missing

In ePBS a builder sends the payload of a block later than the block, or never. Nodes agree on
whether the chain goes on with the payload. So there are three *places* for each block: the block
with its payload still open, with it, and without it. The last two conflict, and both extend the
first. The next block says on which of them it builds. -/

namespace Consensus.Layers.Epbs

variable {B : Type} [PartialOrder B] {onPayload : B → Prop}

/-- What is settled about the payload of a block. -/
inductive Payload where
  | open | paid | missed
  deriving DecidableEq

/-- A place on a chain. `onPayload b` says that `b` builds on the payload of its parent. -/
@[ext] structure Place (onPayload : B → Prop) where
  block : B
  payload : Payload

/-- `x` is below `y`: the same block, with nothing settled otherwise, or a later block. If the
payload of `x` is settled, the next block after `x` must build on it, or do without it. -/
instance : PartialOrder (Place onPayload) where
  le x y := (x.block = y.block ∧ (x.payload = .open ∨ x.payload = y.payload)) ∨
    (x.block < y.block ∧ (x.payload = .open ∨
      ∃ c, x.block ⋖ c ∧ c ≤ y.block ∧ (onPayload c ↔ x.payload = .paid)))
  le_refl x := Or.inl ⟨rfl, Or.inr rfl⟩
  le_trans := by
    rintro ⟨a, p⟩ ⟨b, q⟩ ⟨c, t⟩ (⟨h, h'⟩ | ⟨h, h'⟩) (⟨i, i'⟩ | ⟨i, i'⟩) <;> simp only at h h' i i' ⊢
    · exact Or.inl ⟨h.trans i, h'.elim Or.inl fun e => e ▸ i'⟩
    · subst h
      exact Or.inr ⟨i, h'.elim Or.inl fun e => e ▸ i'⟩
    · subst i
      exact Or.inr ⟨h, h'⟩
    · exact Or.inr ⟨h.trans i, h'.imp_right fun ⟨d, h1, h2, h3⟩ => ⟨d, h1, h2.trans i.le, h3⟩⟩
  le_antisymm := by
    rintro ⟨a, p⟩ ⟨b, q⟩ (⟨h, h'⟩ | ⟨h, -⟩) (⟨i, i'⟩ | ⟨i, -⟩) <;> simp only at h i
    · subst h
      simp only at h' i'
      rcases h' with rfl | rfl
      · rcases i' with rfl | rfl <;> rfl
      · rfl
    · exact absurd h i.ne'
    · exact absurd i h.ne'
    · exact absurd h i.asymm

instance [OrderBot B] : OrderBot (Place onPayload) where
  bot := ⟨⊥, .open⟩
  bot_le x := (bot_le (a := x.block)).eq_or_lt.imp (fun h => ⟨h, Or.inl rfl⟩)
    fun h => ⟨h, Or.inl rfl⟩

/-- **Which place a vote of slot `s` can name.** The payload of a block of this slot is still open.
For an older block an honest vote says whether the payload is there. A vote that leaves this open
counts for the block and all below it, but for neither side of its payload. -/
def Place.Fits (slot : B → Nat) (s : Nat) (X : Place onPayload) : Prop :=
  slot X.block ≤ s ∧ (slot X.block = s → X.payload = .open)

end Consensus.Layers.Epbs
end
