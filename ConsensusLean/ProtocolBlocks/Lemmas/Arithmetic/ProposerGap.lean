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

/-- **The duty gap of a recurrence.** With offset `0` in the pattern, every slot window
`[a, a + gap)` inside `[s₀, N]` has a slot whose selected keys are honest and ready, when
`max start 0 + slotLen ≤ slotTime s₀` and the pattern of slot `N` ends by `stop` and by the
horizon. -/
theorem recurrence_gap (h : PatternRecurrence p key sel G ρ c start stop)
    (h0 : 0 ∈ ρ.pattern.offsets) {s₀ N : Nat}
    (hs : max start 0 + G.slotLen ≤ G.slotTime s₀)
    (hstop : G.slotTime N + (ρ.pattern.span : Time) * G.slotLen ≤ stop)
    (hhor : G.slotTime N + (ρ.pattern.span : Time) * G.slotLen ≤ p.horizon) :
    ∀ a, s₀ ≤ a → a + (ρ.gap : Nat) ≤ N + 1 → ∃ x, a ≤ x ∧ x < a + (ρ.gap : Nat) ∧
      HonestReadyIn p key sel x c (G.slotTime x) (ρ.hold * p.env.ΔAC) := by
  intro a ha haN
  have hL := G.slotLen_pos
  have hlen : (ρ.len : Time) = ((ρ.gap : Nat) : Time) + (ρ.pattern.span : Time) := by
    simp [Recurrence.len]
  have hg1 : 1 ≤ (ρ.gap : Nat) := ρ.gap.pos
  have haN' : ((a : Time) + ((ρ.gap : Nat) : Time)) ≤ (N : Time) + 1 := by exact_mod_cast haN
  have hsa : G.slotTime s₀ ≤ G.slotTime a := by
    unfold TimeGrid.slotTime
    have : (s₀ : Time) ≤ (a : Time) := by exact_mod_cast ha
    exact mul_le_mul_of_nonneg_right this hL.le
  have hend : G.slotTime a - G.slotLen + (ρ.len : Time) * G.slotLen ≤
      G.slotTime N + (ρ.pattern.span : Time) * G.slotLen := by
    unfold TimeGrid.slotTime
    rw [hlen]
    linarith [mul_le_mul_of_nonneg_right haN' hL.le]
  obtain ⟨s, hs₁, hs₂, hall⟩ := h (G.slotTime a - G.slotLen) (by linarith)
    (hend.trans hstop) (hend.trans hhor)
  have hall0 := hall 0 h0
  rw [Nat.add_zero] at hall0
  unfold TimeGrid.slotTime at hs₁ hs₂
  have hlo : ((a : Time) - 1) * G.slotLen < (s : Time) * G.slotLen := by linarith
  have hhi : (s : Time) * G.slotLen ≤ ((a : Time) - 1 + ((ρ.gap : Nat) : Time)) * G.slotLen := by
    linarith
  have hlo' : (a : Int) - 1 < (s : Int) := lt_of_mul_lt_mul_right hlo hL.le
  have hhi' : (s : Int) ≤ (a : Int) - 1 + ((ρ.gap : Nat) : Int) :=
    le_of_mul_le_mul_right hhi hL
  refine ⟨s, ?_, ?_, hall0⟩
  · omega
  · omega

end Consensus.ProtocolBlocks

end
