module
public import ConsensusLeanTest.Layers.Steps.Generic.Step

public section

/-! # Guarantees carry over a step -/

namespace Consensus.Layers.Steps

variable {V L L' Item Item' : Type} {d : Shown V L' Item'} {a : Shown V L Item}
  {at' : Nat → Nat} {ledger : L → L'} {f' : V → Nat → L'} {f : V → Nat → L} {from' t₀ D' D : Int}

/-- **Safety carries over.** -/
theorem Reads.safe (h : Reads d a at' ledger f' f from' t₀) (ha : a.Safe f t₀) :
    d.Safe f' from' := by
  refine ⟨fun u v i j hi hti hj htj hu hv => ?_, fun v i j hi hti hij hj htj hu hv => ?_⟩
  · rw [h.read u i hi hti hu, h.read v j hj htj hv]
    exact (ha.1 u v _ _ (h.occurs i hi hti).1 (h.occurs i hi hti).2 (h.occurs j hj htj).1
      (h.occurs j hj htj).2 (h.ready u i hi hti hu) (h.ready v j hj htj hv)).imp
      (h.below _ _) (h.below _ _)
  · rw [h.read v i hi hti hu, h.read v j hj htj hv]
    exact h.below _ _ (ha.2 v _ _ (h.occurs i hi hti).1 (h.occurs i hi hti).2 (h.mono i j hij)
      (h.occurs j hj htj).1 (h.occurs j hj htj).2 (h.ready v i hi hti hu) (h.ready v j hj htj hv))

/-- **Liveness carries over, with its deadline**, once the deadlines fit. -/
theorem Deadlines.live (h : Deadlines d a ledger f' f from' D' t₀ D) (ha : a.Live f t₀ D) :
    d.Live f' from' D' := by
  intro x t t' hx ht hl v hv
  obtain ⟨y, u, u', hy, hu, hl', hv', he, hlist⟩ := h.offered x t t' hx ht hl v hv
  exact he ▸ hlist _ (ha y u u' hy hu hl' v hv')

end Consensus.Layers.Steps
end
