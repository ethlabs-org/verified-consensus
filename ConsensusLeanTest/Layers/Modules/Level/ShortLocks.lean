module
public import ConsensusLeanTest.Layers.Modules.Chain.Combine
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Feature.Lifetime
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals

@[expose] public noncomputable section

/-! # Goldilocks on paper, with a lock lifetime of its own

A lock still needs `k` results in a row, but binds votes in slots `j + 2` to `j + l` only. -/

namespace Consensus.Layers.Modules.ShortLocks

variable {V B : Type} [PartialOrder B] [OrderBot B] (k l : Nat)

/-- The design. -/
def design : Design V B := .plain ((slow k).upTo l)

/-- **The claims**, with `l` for `k` where the lifetime matters: the chain recovers sooner after an
outage, and survives outages of less than `l` slots. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k l : Nat), 2 ≤ l →
  l ≤ k →
  let D : Design V B := design k l
  let calm := recovering D (k + l - 2)
  Offers D (Led.chain (D := D)) calm (Led.Due calm) (fun _ => True) k l

end Consensus.Layers.Modules.ShortLocks
end
