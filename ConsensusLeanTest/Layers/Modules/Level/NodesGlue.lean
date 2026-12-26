module
public import ConsensusLeanTest.Layers.Modules.Level.NodesObligations
public import ConsensusLeanTest.Layers.Modules.Level.PaperGlue
public import ConsensusLeanTest.Layers.Modules.Node.Glue

public section

/-! # The claims of the node level follow from those of the paper level -/

namespace Consensus.Layers.Modules.Nodes

theorem claims (paper : Paper.Claims) (fits : Slow.Fits) (coded : SlowCoded)
    (follows : Node.Follows) (locks : Node.LocksKept) (good : Node.GoodSlots) : Claims := by
  intro V B _ _ _ k hk
  have h : Node.Linked (code k : Node.Code V B) (Paper.design k) :=
    Node.linked follows locks good (fun _ => measure_ncard) hk le_rfl (coded V B k (by omega))
      (Slow.backed (by omega)) Slow.shrinks (fits V B k hk)
  refine h.meets (p := Paper.calm k) (fun r hr g s hs => ?_) (paper V B k hk).1
  have hg := fun i hi => (h.good r hr i (hs.1 i hi)).1
  rcases hs with ⟨-, rfl | hs⟩
  · exact Or.inl ⟨rfl, fun i => hg i (Nat.zero_le i)⟩
  · exact Or.inr ⟨hg, by simp only [code] at hs; omega⟩

end Consensus.Layers.Modules.Nodes
end
