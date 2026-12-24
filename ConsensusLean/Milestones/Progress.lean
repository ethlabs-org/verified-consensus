module
public import ConsensusLean.Spec.Blocks.Progress

@[expose] public section

/-! # Slots at a time, and progress requirements with room for bad slots

What the chain shapes use of the time grid and of progress requirements beyond
`Spec/Blocks/TimeGrid` and `Spec/Blocks/Progress`. -/

namespace Consensus.Blocks

namespace TimeGrid

variable (G : TimeGrid)

/-- The slot containing observation time `t`, clamped to slot zero before time
zero. Unlike `slotAt?`, this reads between boundaries and has no phase offset. -/
def slotOf (t : Time) : Slot := (t / G.slotLen).toNat

/-- The slot whose time plus `off` is `t`, if any. -/
def slotAt? (off t : Time) : Option Slot :=
  if 0 ≤ t - off ∧ (t - off) % G.slotLen = 0 then some ((t - off) / G.slotLen).toNat
  else none

end TimeGrid

/-- `n` consecutive honest proposers: the pattern `[0, …, n − 1]`. -/
def Pattern.range (n : ℕ+) : Pattern := ⟨List.range n, by simp⟩

/-- A progress requirement: pattern recurrence (slot proposers), or a bound on
the validators that are not ready at each time (round-robin leaders). The bound is a pointwise
placeholder; for `m ≥ card V` it holds trivially, and the liveness it feeds is reader-conditional,
so it then owes nothing where nobody is ready. -/
inductive ProgressReq where
  | recur (ρ : Recurrence)
  | notReadyAtMost (m : ℕ+)

/-- A recurrence leaves room for a bad proposer slot in every window:
`span + 2 ≤ gap`. With a bad slot every `span + 2` slots, every window of
`gap` slots holds a bad slot and a start slot whose whole pattern avoids the
bad slots (`patternRecurrence_of_periodic`; the run-level witness is
`RealizableActive.badProposer`). A gap of one slot (an honest ready proposer
in *every* slot) or a pattern without slack is rejected
(`ProgressReq.Tolerates`; test `recur_single_one_not_tolerant`). -/
def Recurrence.BadSlotSlack (ρ : Recurrence) : Prop := ρ.pattern.span + 2 ≤ (ρ.gap : Nat)

instance (ρ : Recurrence) : Decidable ρ.BadSlotSlack := by
  unfold Recurrence.BadSlotSlack; infer_instance

variable {V : Type} [Fintype V]

/-- At most `m` validators are not ready (faulty, or honest and not ready) at
`t`. -/
def _root_.Consensus.EnvPoint.NotReadyAtMost [DecidableEq V] (p : EnvPoint V) (m : Nat)
    (c t : Time) : Prop :=
  Fintype.card V ≤ (p.readyAt c t).card + m

/-- At most `m` validators are not ready at every time of `[max start 0, stop]`
within the horizon. No bound on `m` against the validator count: `m ≥ card V`
holds trivially (`NotReadyOn.of_card_le`), which is what lets a contract index
by every `m` for a fixed population (L0 `Realizable` fixes `V` before the
index); the liveness it feeds (`ProposalLiveReady`) is reader-conditional, so a
trivial bound owes nothing where nobody is ready. -/
def NotReadyOn [DecidableEq V] (p : EnvPoint V) (m : Nat) (c start stop : Time) : Prop :=
  ∀ t, max start 0 ≤ t → t ≤ stop → t ≤ p.horizon → p.NotReadyAtMost m c t

end Consensus.Blocks

end
