module
public import ConsensusLean.Init
public import Mathlib.Data.Set.Basic

@[expose] public section

/-! # Leaders that come in time

`TimelyLeaders O c δ`: honest leaders at the slots `O`, counted from the first one, come soon enough
to finalize it. A height that is entered is left again before it can time out, whatever the length
of the whole window. The slots do not depend on a protocol. -/

namespace Consensus.ProtocolBlocks

/-- **The leaders at the slots `O` come in time**, for votes that need at most `c` slots and a
timeout of `δ` slots. Two steps of at least `c` slots lead from the leader at `0` to one at `m₂`,
and every slot `e` from `1` to `m₂` is served: a leader `a` is at `e` or later, and a leader `b`, at
least `c` slots after `a`, comes before a height entered at `e` can time out. -/
structure TimelyLeaders (O : Set Nat) (c δ : Nat) : Prop where
  first : 0 ∈ O
  served : ∃ m₁ ∈ O, ∃ m₂ ∈ O, c ≤ m₁ ∧ m₁ + c ≤ m₂ ∧
    ∀ e, 1 ≤ e → e ≤ m₂ → ∃ a ∈ O, ∃ b ∈ O, e ≤ a ∧ a + c ≤ b ∧ b < e + δ

end Consensus.ProtocolBlocks

end
