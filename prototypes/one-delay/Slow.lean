module
public import ConsensusLean.Spec.Problem.Network
public import Mathlib.Tactic.Linarith
namespace Consensus.CommLog
variable {V M : Type} (p : EnvPoint V) (L : CommLog V M)
/-- Delivery within a shorter delay is delivery within a longer one. -/
theorem slowWithin_mono {D D' g : Time} (hD : 1 ≤ D) (h : D ≤ D')
    (H : L.SlowWithin p D g) : L.SlowWithin p D' g := by
  intro v m t hs hv hC w a hta _ hh hw haw
  have h1 : max a g + D - 1 ≤ max a g + D' - 1 := by linarith
  have h0 : a ≤ max a g + D - 1 := by linarith [le_max_left a g]
  obtain ⟨t', ht', hr, hn⟩ := H v m t hs hv hC w a hta (le_trans h1 hh)
    (le_trans h1 hh) (fun hf => hw (p.faultyAt_mono h1 hf))
    (fun u hu hu' => haw u hu (le_trans hu' h1))
  refine ⟨t', le_trans ht' h1, hr, fun u hu hu' hwk => ?_⟩
  simp only at ht' hn hu' haw
  by_cases hc : u ≤ max a g + D - 1
  · exact hn u hu hc hwk
  · have := haw (u - 1) (by have := not_le.mp hc; have := Int.le_sub_one_of_lt this; exact le_trans h0 this)
      (le_trans (by linarith) hu')
    simp [Wakes, this] at hwk
/-- With a bound that passes the horizon, nothing is owed for slow messages. -/
theorem slowWithin_of_horizon {D g : Time} (h : p.horizon < g + D - 1) : L.SlowWithin p D g := by
  intro v m t _ _ _ w a _ _ hh
  exact absurd hh (not_le.mpr (by linarith [le_max_right a g]))
#print axioms slowWithin_mono
#print axioms slowWithin_of_horizon
end Consensus.CommLog
