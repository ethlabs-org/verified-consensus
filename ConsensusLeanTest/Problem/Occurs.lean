module
public import ConsensusLean.Spec.Occurs
import ConsensusLean.Lemmas.Model.Causal
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # What the outage fields of `Occurs` reject

`not_lateMessage_of_psync`: no message is late on a synchronous run. So a run that loses and delays
nothing does not show that the outage regime occurs. -/

namespace Consensus
open Model

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

/-- A synchronous run has no late message in an outage that ends by its horizon. -/
theorem not_lateMessage_of_psync (rho : Run F E) (h : rho.log.PSync rho.point 0) {b₀ b₁ : Time}
    (h0 : 0 ≤ b₀) (hb : b₁ ≤ rho.horizon) : ¬ LateMessage rho b₀ b₁ := by
  rintro ⟨v, w, o, t, -, ht, ht', hs, hslow, hw, hlate⟩
  have hΔ := E.ΔAC_pos
  have hd : max t 0 + E.ΔAC - 1 < b₁ := by
    rw [max_eq_left (h0.trans ht)]
    dsimp only [Time] at *
    omega
  have honest : ∀ u ∈ [v, w], ∀ s ≤ rho.horizon, rho.point.HonestAt u s := fun u hu s hs hf =>
    (hw u hu).1 (rho.faultyAt_mono hs hf)
  obtain ⟨s, hsd, hheld, -⟩ := h.msgs v o t hs
    (honest v (by simp) t (by linarith)) hslow w t le_rfl
    (hd.le.trans hb) (hd.le.trans hb) (honest w (by simp) _ (hd.le.trans hb))
    fun u hu hu' => (hw w (by simp)).2 u ((h0.trans ht).trans hu) (hu'.trans (hd.le.trans hb))
  obtain ⟨k, e, he, hes, hview⟩ : ∃ k e, rho.events[k]? = some e ∧ e.time = s ∧
      o ∈ rho.ViewIdx w (k + 1) := by
    rcases hheld with ⟨k, hse, ho⟩ | ⟨k, hk⟩
    · obtain ⟨e, he, -, hes⟩ := hse.exists_event
      exact ⟨k, e, he, hes, rho.mem_viewIdx_iff.2
        ⟨k, o, Nat.lt_succ_self k, Or.inl ⟨s, hse, ho⟩, Obj.Contains.refl o⟩⟩
    · exact ⟨k, _, hk, rfl, rho.mem_viewIdx_iff.2
        ⟨k, o, Nat.lt_succ_self k, Or.inr ⟨s, hk⟩, Obj.Contains.refl o⟩⟩
  refine hlate (k + 1) (List.getElem?_eq_some_iff.1 he).1 ?_ hview
  simp only [Run.cutTime, he, hes]
  exact hsd.trans_lt hd

end Consensus
end
