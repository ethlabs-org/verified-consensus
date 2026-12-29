module
public import ConsensusLean.Milestones.TimelyLeaders
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Proposer gaps

A pattern recurrence gives an honest, ready proposer in every slot window (`recurrence_gap`). A
pattern whose slots come in time leads the run in time (`PatternRecurrence.ledInTime`), and a run
that is led in time has one such proposer in every `X` slots (`LedInTime.single`). -/

namespace Consensus.Blocks

variable {V : Type} [Fintype V] {p : EnvPoint V} {key : Fin (Fintype.card V) ≃ V}
  {sel : Slot → Finset (Fin (Fintype.card V))} {G : TimeGrid} {dur start stop : Time}

/-- A recurring pattern whose slots come in time leads the run in time. -/
theorem PatternRecurrence.ledInTime {ρ : Recurrence} {c δ : Nat}
    (h : PatternRecurrence p key sel G ρ dur start stop)
    (ht : ProtocolBlocks.TimelyLeaders
      {j | j ∈ ρ.pattern.offsets ∧ j + 1 ≠ ρ.pattern.span} c δ) :
    LedInTime p key sel G c δ ρ.pattern.span ρ.gap ρ.hold dur start stop := by
  intro t h0 h1 h2
  obtain ⟨s, hs, hs', hd⟩ := h t h0 h1 h2
  refine ⟨s, hs, hs', ?_⟩
  obtain ⟨t0, m₁, hm₁, m₂, hm₂, e1, e2, e3⟩ := ht
  have hin : ∀ j, j ∈ ρ.pattern.offsets ∧ j + 1 ≠ ρ.pattern.span →
      (j ≤ ρ.pattern.span ∧ j + 1 ≠ ρ.pattern.span) ∧
        HonestReadyIn p key sel (s + j) dur (G.slotTime (s + j)) ((ρ.hold : Time) * p.env.ΔAC) :=
    fun j hj => ⟨⟨Pattern.le_span hj.1, hj.2⟩, hd j hj.1⟩
  refine ⟨hin 0 t0, m₁, hin _ hm₁, m₂, hin _ hm₂, e1, e2, fun e he he' => ?_⟩
  obtain ⟨a, ha, b, hb, h⟩ := e3 e he he'
  exact ⟨a, hin a ha, b, hin b hb, h⟩

/-- A run that is led in time has an honest, ready proposer in every `X` slots, as long as a whole
window still fits. -/
theorem LedInTime.single {c δ L : Nat} {X : ℕ+} {hold : Nat}
    (h : LedInTime p key sel G c δ L X hold dur start stop) :
    PatternRecurrence p key sel G ⟨Pattern.single, X, hold⟩ dur start
      (min stop p.horizon - (L : Time) * G.slotLen) := by
  intro t ht hst _
  have hlen : ((⟨Pattern.single, X, hold⟩ : Recurrence).len : Time) = ((X : Nat) : Time) := by
    simp [Recurrence.len, Pattern.span_single]
  rw [hlen] at hst
  have hm1 := min_le_left stop p.horizon
  have hm2 := min_le_right stop p.horizon
  obtain ⟨s, hs1, hs2, h0, -⟩ := h t ht (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨s, hs1, hs2, fun j hj => ?_⟩
  obtain rfl : j = 0 := List.mem_singleton.mp hj
  exact h0.2

end Consensus.Blocks

namespace Consensus.ProtocolBlocks

open Consensus.Blocks

variable {V : Type} [Fintype V] {p : EnvPoint V} {key : Fin (Fintype.card V) ≃ V}
  {sel : Slot → Finset (Fin (Fintype.card V))} {G : TimeGrid} {ρ : Recurrence}
  {c start stop : Time}

end Consensus.ProtocolBlocks

end
