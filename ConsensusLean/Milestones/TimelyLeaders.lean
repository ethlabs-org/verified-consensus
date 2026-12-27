module
public import ConsensusLean.Init
public import ConsensusLean.Spec.Blocks.Progress
public import Mathlib.Data.Set.Basic

@[expose] public section

/-! # Leaders that come in time

`TimelyLeaders O c δ`: honest leaders at the slots `O`, counted from the first one, come soon enough
to finalize it. A height that is entered is left again before it can time out, whatever the length
of the whole window. `LedInTime` says that such leaders come again and again on a run. The slots do
not depend on a protocol. -/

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

namespace Consensus.Blocks

variable {V : Type} [Fintype V]

/-- **Led in time** on `[start, stop]`, for windows of `L` slots that start in every `X` slots: from
every time `t` for which `X + L` slots still fit before `stop` and the horizon, one of the next `X`
slots, `s`, is a timely start. The honest, ready leaders at the slots `s + j`, `j ≤ L`, come in time
for votes that need `c` slots and a timeout of `δ` slots (`TimelyLeaders`). A leader at `L - 1` is
left out: the run may end before its proposal and the last one are on one chain. The leaders may
differ from window to window, as with leaders drawn at random. -/
def LedInTime (p : EnvPoint V) (key : Fin (Fintype.card V) ≃ V)
    (sel : Slot → Finset (Fin (Fintype.card V))) (G : TimeGrid) (c δ L : Nat) (X : ℕ+)
    (hold : Nat) (dur start stop : Time) : Prop :=
  ∀ t, max start 0 ≤ t →
    t + (((X : Nat) + L : Nat) : Time) * G.slotLen ≤ stop →
    t + (((X : Nat) + L : Nat) : Time) * G.slotLen ≤ p.horizon →
    ∃ s, t < G.slotTime s ∧ G.slotTime s ≤ t + ((X : Nat) : Time) * G.slotLen ∧
      ProtocolBlocks.TimelyLeaders {j | (j ≤ L ∧ j + 1 ≠ L) ∧
        HonestReadyIn p key sel (s + j) dur (G.slotTime (s + j)) ((hold : Time) * p.env.ΔAC)} c δ

end Consensus.Blocks

end
