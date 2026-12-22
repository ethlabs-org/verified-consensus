module
public import ConsensusLean.Spec.Model.Conditions
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # What a node sends out of its inbox was handed to it before -/

namespace Consensus.Model.Run

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    {E : Env V}

omit [Fintype V] [DecidableEq V] in
theorem mem_mempool {inbox : V → Time → List Tx} {v : V} {t : Time} {x : Tx}
    (h : x ∈ mempool inbox v t) : ∃ s, 0 ≤ s ∧ s ≤ t ∧ x ∈ inbox v s := by
  unfold mempool at h
  split at h
  · cases h
  · obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 h
    obtain ⟨k, hk, rfl⟩ : ∃ k ∈ List.range (t.toNat + 1), s = (k : Time) := by simpa using hs
    have := List.mem_range.1 hk
    refine ⟨k, Int.natCast_nonneg k, ?_, hx⟩
    dsimp only [Time] at *
    omega

omit [DecidableEq V] in
/-- An event before cut `i` is at a time no later than the cut's. -/
theorem time_le_cutTime {rho : Run F E} (hs : rho.StructuralValid) {i j : Nat}
    (hi : i ≤ rho.events.length) (hj : j < i) {e : Event V (protoOf F E).Object}
    (he : rho.events[j]? = some e) : e.time ≤ rho.cutTime i := by
  cases i with
  | zero => omega
  | succ m =>
    have hm := List.getElem?_eq_getElem (show m < rho.events.length by omega)
    simp only [cutTime, hm]
    rcases Nat.lt_or_ge j m with h | h
    · obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.1 he
      rcases List.pairwise_iff_getElem.1 hs.sorted j m hjl (by omega) h with h | ⟨h, -⟩ <;>
        exact h.le
    · obtain rfl : j = m := by omega
      rw [hm] at he
      exact (Option.some.inj he) ▸ le_rfl

omit [DecidableEq V] in
/-- A transaction of the mempool with which `u` acted before cut `i` was in an inbox by then. -/
theorem inbox_of_mempool {rho : Run F E} (hs : rho.StructuralValid) {i j : Nat} {u : V} {t : Time}
    (hi : i ≤ rho.events.length) (hj : j < i) (hse : rho.SendsAt u j t) {x : Tx}
    (hx : x ∈ mempool rho.inbox u t) :
    ∃ w s, 0 ≤ s ∧ s ≤ rho.cutTime i ∧ x ∈ rho.inbox w s := by
  obtain ⟨s, h0, hst, hx⟩ := mem_mempool hx
  refine ⟨u, s, h0, hst.trans ?_, hx⟩
  rcases hse with he | ⟨_, he⟩ <;> exact time_le_cutTime hs hi hj he

end Consensus.Model.Run

end
