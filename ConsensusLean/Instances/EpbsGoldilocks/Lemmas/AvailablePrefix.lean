module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # Actual extending signatures at a confirming tally

The optimistic threshold counts actual extending HEAD signatures for each FULL ancestor,
including a status bound implicitly by a beacon header. -/

public section

namespace Consensus.EpbsGoldilocks

namespace Confirmation

variable {n : Nat}

/-- Actual extending signatures for a descendant are also signatures for its ancestor. -/
theorem actual_subset_of_extends {Φ : Frame n} (V : Declaration n Node) {a x : Node}
    (h : Extends Φ a x) : actual Φ V x ⊆ actual Φ V a := by
  classical
  intro i hi
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hv, hx, hRoot⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h.trans hx, hRoot⟩, rfl⟩

/-- Optimistic confirmation counts three quarters of assigned signatures for every refined
ancestor, whether explicitly voted or reached through a binding header. -/
theorem actual_quorum_of_optimisticSelect {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}
    {t : Time} {joined : Prop} {veto : Node → Prop} {V : Declaration sp.n Node} {a x : Node}
    (hConfirmed : optimisticSelect sp Φ t joined veto V = some x)
    (hAncestor : Extends Φ a x) :
    3 * sp.committeeSize ≤ 4 * (actual Φ { V with held := V.support } a).card := by
  classical
  simp only [optimisticSelect] at hConfirmed
  split at hConfirmed
  · have h := (deepest_mem hConfirmed).2.2
    have hCount := Finset.card_le_card
      (actual_subset_of_extends { V with held := V.support } hAncestor)
    omega
  · contradiction

end Confirmation

end Consensus.EpbsGoldilocks

end
