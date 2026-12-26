module
public import ConsensusLeanTest.Layers.Modules.Restart.Link
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

@[expose] public section

/-! # What has to be proved about restarts -/

namespace Consensus.Layers.Modules.Node

/-- **A restart loses no lock that matters**: the locks that a node remembers are those of the
design, if a lock rests on all kept results. A node that did not take part in a slot has no result
of it. -/
def Remembers : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (c : Code V B)
  (D : Design V B), 1 ≤ c.keep → c.Implements D → D.locks.Backed c.life → D.locks.Rooted c.keep →
  ∀ r : Run V B, (∀ s, ∀ v ∉ r.awake s, r.result v s = none) → ∀ v j s, j + 2 ≤ s →
    remembered c r v j s = D.locks r v j s

end Consensus.Layers.Modules.Node
end
