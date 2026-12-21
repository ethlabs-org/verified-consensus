module
public import ConsensusLean.Spec.Problem.Regimes
public import ConsensusLean.Spec.Model.System
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public section
namespace Consensus
variable {V : Type} [Fintype V] [DecidableEq V] {S : System V} {Prog : Type}

/-- If the protocol observes one validator `d`, Sleepy at θ = 1/2 says that `d` is ready and
honest at every time. -/
theorem sleepy_singleton {X : External S} {K : Contract Prog} {r : S.Run} {d : V}
    (hθ : K.params.θ = 1 / 2) (hsel : ∀ t, X.selected (S.pt r).env (X.ext r) t = {d})
    (h : S.Sleepy X K r) {t : Time} (h0 : 0 ≤ t) (ht : t ≤ (S.pt r).horizon) :
    d ∈ ((S.pt r).retain ((S.pt r).lookAhead (S.committeeAheadDur K r) t)).readyAt
      (S.cDur K r) t := by
  have hc := h.2.2 t h0 ht (by rw [hsel]; exact Finset.singleton_nonempty d)
  simp only [hsel, hθ, le_refl, ite_true] at hc
  by_contra hd
  rw [Finset.inter_singleton_of_notMem hd] at hc
  simp only [Finset.card_empty, Nat.cast_zero, zero_add] at hc
  exact absurd hc (not_lt.mpr (by positivity))

/-- And Healthy at βK ≤ 1 says that `d` is never faulty. -/
theorem healthy_singleton {X : External S} {K : Contract Prog} {r : S.Run} {d : V} {g : Time}
    (hβ : K.params.βK ≤ 1) (hsel : ∀ t, X.selected (S.pt r).env (X.ext r) t = {d})
    (h : S.Healthy X K g r) (hg : max g 0 ≤ (S.pt r).horizon) :
    d ∉ (S.pt r).faultyAt (S.pt r).horizon := by
  intro hd
  have hc := h.2.2.2 (max g 0) le_rfl hg (by rw [hsel]; exact Finset.singleton_nonempty d)
  rw [hsel, Finset.inter_singleton_of_mem hd] at hc
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hc
  linarith
end Consensus
end
