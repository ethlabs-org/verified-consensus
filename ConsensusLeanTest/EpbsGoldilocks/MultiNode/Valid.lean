module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Trace

@[expose] public section

/-! # The two-node run: validity

Every delivery of the run is the release of an earlier event, or the unsigned sample `oObs`
(`deliveries`); so signatures are unforgeable and credentials sound (`unforgeable_of`,
`credentials_of`). The schedule is the ticks of both nodes at `0, …, 5` with four deliveries
(`run2_valid`). The hash is injective (`run2_noExcuse`). -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

theorem run2_events : run2.events = evC0 ++ restC := rfl

theorem events_lt {i : Nat} {e : Event V2 P2.Object} (h : run2.events[i]? = some e) : i < 16 :=
  evC_length ▸ (List.getElem?_eq_some_iff.1 h).1

theorem oBid_released : oBidE ∈ run2.releasesAt 5 := (chain1 restC).2.2.2.1

theorem oItem_released : oItemE ∈ run2.releasesAt 9 := (chain0 restC).2.2.2.2.1

theorem contains_leaf {o d : P2.Object} (h : o.carried = []) (hc : Obj.Contains o d) : d = o := by
  rcases hc.cases with rfl | ⟨x, hx, -⟩
  · rfl
  · rw [h] at hx; cases hx

/-- Every delivery is an earlier release, or the unsigned sample, which carries nothing. -/
theorem deliveries : DelivOk (evC0 ++ restC) := by
  intro i w o t hd
  have hi := events_lt hd
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e0 restC] at hd; cases hd
  · rw [e1 restC] at hd; cases hd
  · rw [e2 restC] at hd; cases hd
  · rw [e3 restC] at hd; cases hd
  · rw [e4 restC] at hd; cases hd
  · rw [e5 restC] at hd; cases hd
  · rw [e6 restC] at hd; cases hd; exact Or.inr ⟨5, by decide, oBid_released⟩
  · rw [e7 restC] at hd; cases hd
  · rw [e8 restC] at hd; cases hd
  · rw [e9 restC] at hd; cases hd
  · rw [e10 restC] at hd; cases hd
  · rw [e11 restC] at hd; cases hd; exact Or.inr ⟨9, by decide, oItem_released⟩
  · rw [e12] at hd; cases hd
    exact Or.inl fun d hc => by rw [contains_leaf rfl hc]; rfl
  · rw [e13] at hd; cases hd; exact Or.inr ⟨11, by decide, oEnv_released⟩
  · rw [e14] at hd; cases hd
  · rw [e15] at hd; cases hd

theorem oObs_ne_env : oObsE ≠ oEnvE := fun h => by
  have := congrArg Obj.auth h
  cases this

theorem run2_valid : run2.ExecutionValid where
  horizon_nonneg := by decide
  sorted := by
    rw [run2_events, evC_eq]
    simp [Event.keyLe, Event.time, Event.phase, tk]
  nodup := by
    rw [run2_events, evC_eq]
    simp [tk, oObs_ne_env]
  in_horizon e he := by
    rw [run2_events, evC_eq] at he
    simp only [tk, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> decide
  honest_only _ _ := Finset.notMem_empty _
  tick_total v t h0 h5 _ _ := by
    have h5' : (t : Int) ≤ 5 := h5
    have h0' : (0 : Int) ≤ t := h0
    have ht : ((t.toNat : Nat) : Int) = t := Int.toNat_of_nonneg h0
    have hn : t.toNat ≤ 5 := Int.toNat_le_toNat h5'
    rw [← ht, run2_events, evC_eq]
    generalize t.toNat = n at hn
    rcases fin2_cases v with rfl | rfl <;>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tk]
  tick_awake _ _ _ := rfl
  deliver_awake _ _ _ _ := rfl
  restart_at_wake v t h := by
    rw [run2_events, evC_eq] at h
    simp [tk] at h
  wake_restart _ _ _ _ _ h := by cases h.2
  unforgeable := unforgeable_of deliveries
  selValid := sel_valid
  credentials := credentials_of deliveries

theorem run2_noExcuse : ¬ (epbsSystem ep2 V2).Excuse R2 := by
  rintro ⟨x, y, hxy, -, -, h⟩
  exact hxy (hash2_injective h)

end Consensus.EpbsGoldilocks.MultiNode
