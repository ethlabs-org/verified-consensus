module
public import ConsensusLeanTest.Layers.Modules.Feature.Weights
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

public section

/-! # Weights add up -/

namespace Consensus.Layers.Modules

theorem measure_weigh {V : Type} [Finite V] (weight : Nat → V → Nat) (s : Nat) :
    Measure (weigh weight s) where
  empty := finsum_mem_empty
  mono A A' h := by
    have e := finsum_mem_union (f := weight s) (Set.disjoint_sdiff_right (s := A) (t := A'))
      (Set.toFinite _) (Set.toFinite _)
    rw [Set.union_sdiff_cancel h] at e
    exact (Nat.le_add_right _ _).trans e.ge
  add A A' := finsum_mem_union_inter (Set.toFinite _) (Set.toFinite _)

end Consensus.Layers.Modules
end
