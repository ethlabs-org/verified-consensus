module
public import ConsensusLeanTest.Layers.Chain.Run
public import ConsensusLeanTest.Layers.Chain.Weight
public import ConsensusLeanTest.Layers.Chain.Combine
public import ConsensusLeanTest.Layers.FastLocks.Rule
public import ConsensusLeanTest.Layers.Paper.OneProposal
public import ConsensusLeanTest.Layers.Paper.SlowLocks

@[expose] public section

/-! # The paper level with fast locks and weights -/

namespace Consensus.Layers.FastWeights

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol.** Half of the committee is by weight too. -/
noncomputable def goldilocks (k c : Nat) (w : Nat → V → Nat) (committee : Nat → Set V) :
    Parts V B :=
  let size := fun s => weight (w s)
  let locks := (slowLocks k).and (fastLocks size committee fun j _ => j + c)
  simple size { writes := locks } oneProposal

/-- **What is claimed**: the same as with fast locks and one vote each. -/
def Claims (k c : Nat) : Prop := ∀ (w : Nat → V → Nat) (committee : Nat → Set V) (r : Run V B),
  let P := goldilocks V B k c w committee
  r.Follows P → r.HasHeads P ∧ (r.outcome P).Safe k 0 ∧ (r.outcome P).Live k 0 ∧
    ((∀ s, 2 * P.size s (r.others s) < P.size s (committee s)) → (r.outcome P).Survives k k)

end Consensus.Layers.FastWeights
end
