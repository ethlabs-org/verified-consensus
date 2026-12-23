module
public import ConsensusLean.Spec.Blocks.TimeGrid
public import Mathlib.Data.PNat.Basic

@[expose] public section

/-! # Progress requirements (building block)

Leader-based progress over a time grid, in two forms (`ProgressReq`):

* `recur ρ`: a slot pattern (nonempty offsets) recurs, honest and ready,
  within every window of `gap` slots (slot proposers);
* `notReadyAtMost m`: at most `m` validators are not ready at each time (for
  `m ≥ card V` this holds trivially; the liveness it feeds is
  reader-conditional, so it then owes nothing where nobody is ready).
  It is a pointwise bound (see the README's Scope for the round-robin
  caveat).

Both are typed over the environment point, the PKI and the selection only:
they cannot see events, states or the hash. Admissibility is by typing: a
pattern is nonempty, a gap and a bound are positive.

A requirement holds on a window `[start, stop]`: windows and times start at or
after `max start 0`, and the **whole pattern** of each window (the window plus
the pattern's span) must end by `stop` and by the horizon. Readiness after `stop`
is not read; a recurrence's proposer hold (`Recurrence.hold`) reads honesty up to
`hold·ΔAC` after a slot time, clamped to the horizon. -/

namespace Consensus.Blocks

/-- A slot pattern: nonempty offsets from a start slot. `[0]` = one honest
proposer; `[0,1,2,3,4]` = Streamlet. -/
structure Pattern where
  /-- Slot offsets from the start slot. -/
  offsets : List Nat
  nonempty : offsets ≠ []

/-- One honest proposer: the pattern `[0]`. -/
def Pattern.single : Pattern := ⟨[0], by simp⟩

/-- The largest offset of a pattern. -/
def Pattern.span (P : Pattern) : Nat := P.offsets.foldr max 0

/-- A recurrence: a pattern recurring within every window of `gap` slots;
`gap` is positive by type. -/
structure Recurrence where
  /-- The pattern that must recur. -/
  pattern : Pattern
  /-- The window length in slots. -/
  gap : ℕ+
  /-- Proposer look-ahead, a `ΔAC`-coefficient: a good proposer of a slot is
  ready at its slot time and still honest `hold·ΔAC` later, while the slot's
  votes are cast (its key cannot contradict its proposal in that time). `0`:
  honest at the slot time. A larger hold is a stronger premise. -/
  hold : Nat := 0

/-- The slots a recurrence window reads: the window plus the pattern's span. -/
def Recurrence.len (ρ : Recurrence) : Nat := (ρ.gap : Nat) + ρ.pattern.span

/-- A progress requirement: pattern recurrence (slot proposers), or a bound on
the validators that are not ready (round-robin leaders). -/
inductive ProgressReq where
  | recur (ρ : Recurrence)
  | notReadyAtMost (m : ℕ+)

variable {V : Type} [Fintype V]

/-- The keys selected for slot `s` form a nonempty set, and each is ready at
`t` (ready includes honest at `t`) and still honest at `t + h`, clamped to the
horizon (`EnvPoint.lookAhead`; nothing executes after it). -/
def HonestReadyIn (p : EnvPoint V) (key : Fin (Fintype.card V) ≃ V)
    (sel : Slot → Finset (Fin (Fintype.card V))) (s : Slot) (c t h : Time) : Prop :=
  (sel s).Nonempty ∧ ∀ k ∈ sel s, p.Ready c (key k) t ∧ p.HonestAt (key k) (p.lookAhead h t)

/-- Pattern recurrence on `[start, stop]`: every window `(t, t + gap·slotLen]`
with `t ≥ max start 0` whose whole pattern ends by `stop` and by the horizon
(`t + (gap + span)·slotLen ≤ min stop horizon`) contains a start slot `s` at
which the whole pattern is honest and ready: for each offset `j`, the keys
selected for slot `s + j`, ready at the time of slot `s + j` and still honest
`hold·ΔAC` later. -/
def PatternRecurrence (p : EnvPoint V) (key : Fin (Fintype.card V) ≃ V)
    (sel : Slot → Finset (Fin (Fintype.card V))) (G : TimeGrid) (ρ : Recurrence)
    (c start stop : Time) : Prop :=
  ∀ t, max start 0 ≤ t → t + (ρ.len : Time) * G.slotLen ≤ stop →
    t + (ρ.len : Time) * G.slotLen ≤ p.horizon →
    ∃ s, t < G.slotTime s ∧
      G.slotTime s ≤ t + ((ρ.gap : Nat) : Time) * G.slotLen ∧
      ∀ j ∈ ρ.pattern.offsets, HonestReadyIn p key sel (s + j) c (G.slotTime (s + j))
        ((ρ.hold : Time) * p.env.ΔAC)

end Consensus.Blocks
end
