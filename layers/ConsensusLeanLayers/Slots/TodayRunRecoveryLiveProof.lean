module
public import ConsensusLeanLayers.Slots.TodayRunLeaders
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunRecoveryProof
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLeanLayers.Slots.TodayRunCatchUp

public section

/-! # Transactions get in once today's engine has recovered: the proof

A sole leader comes with all transactions every `X` slots (`brings` in `TodayRunLeaders`).
`Recovered.live` then says that every node that is awake confirms the block. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-- The outcome is about the same leaders with either setting. -/
private theorem leader_same [Ordered S rho hn] {c W η : Time} :
    (outcomeOf on (run S rho hn c W η on)).onlyLeader =
      (run S rho hn c W η on).outcome.onlyLeader := by
  cases on <;> rfl

/-- **After recovery transactions get in within a bounded time.** The run has recovered in slot
`a`. -/
theorem live_from {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst W till : Time}
    {s₀ : Nat} (hc : Faithful S rho on) (h : ServiceRun S rho A X gst s₀ W till)
    (hled : LedOn (shapeLeaders S) (healthyAdvert A) rho .available X
      (readyFrom (healthyAdvert A) rho gst) rho.horizon) [Ordered S rho hn] {a : Nat}
    (hs₀ : s₀ ≤ a) (hrec : RecoveredFrom on (healthyRun S rho hn A W on) a)
    (hgood : ∀ s ≥ a, time E (4 * s + 2) ≤ rho.horizon →
      (outcomeOf on (healthyRun S rho hn A W on)).good s) {s : Nat} (hs : a ≤ s)
    (hz : time E (4 * (s + (X.1 : Nat)) + 6) ≤ rho.horizon) :
    let o := outcomeOf on (healthyRun S rho hn A W on)
    ∃ b, s < (text S rho hn).slot b ∧ (text S rho hn).slot b ≤ s + (X.1 : Nat) ∧
      (∀ x, rho.point.SubmittedToSome x (time E (4 * s)) → HoldsTx S rho hn b x) ∧
        ∀ n ≥ s + (X.1 : Nat), time E (4 * n + 6) ≤ rho.horizon →
          ∀ v ∈ o.awake n, o.confirms v n b := by
  have hV := textValid (hn := hn) hc
  have live : (outcomeOf on (healthyRun S rho hn A W on)).Live 1 a := by
    cases on <;> exact hrec.live
  have h0 := h.ready.trans (time_le (E := E) (show 4 * s₀ ≤ 4 * a by omega))
  have hg : gst ≤ time E (4 * a) := by
    have h1 : max gst 0 + catchUp rho + 1 ≤ _ := h0
    have c12 := catchUp_ge (rho := rho)
    linarith [le_max_left gst 0, E.ΔAC_pos]
  obtain ⟨n, p, Q, h1, h2, h3, h4, h5⟩ := (brings (X := X.1) (W := W) (η := 0) hc hV
    h.service.sync hg hled h0 le_rfl).next hs ((time_le (by omega)).trans hz)
  rw [← leader_same] at h3
  refine ⟨Q.block, by omega, by omega, h5, fun m hm hz' v hv => ?_⟩
  exact live n p Q ⟨fun i h6 h7 => hgood i h6 ((time_le (by omega)).trans hz), by omega,
    .inr (by omega)⟩ h3 trivial m (by omega)
      (fun i h6 h7 => hgood i (by omega) ((time_le (by omega)).trans hz')) v hv

end Consensus.Layers.Slots.TodayRun
end
