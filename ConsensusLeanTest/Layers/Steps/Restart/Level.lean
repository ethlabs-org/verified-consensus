module
public import ConsensusLeanTest.Layers.Steps.Node.SlowLocks
public import ConsensusLeanTest.Layers.Steps.Paper.OneProposal
public import ConsensusLeanTest.Layers.Steps.Restart.Run
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Goldilocks with slow locks, with nodes that restart -/

namespace Consensus.Layers.Steps.Restart

open Chain Node

variable (V B : Type) [SemilatticeInf B] [OrderBot B]

/-- **The protocol.** -/
noncomputable def goldilocks (k : Nat) : Node.Parts V B :=
  ⟨fun _ A => A.ncard, slowKeeper k, oneProposal⟩

/-- **What is claimed**: the same as at the paper level. -/
def Claims (k : Nat) : Prop := ∀ r : Run (goldilocks V B k), r.Follows →
  (∀ g, r.outcome.Safe k g) ∧ (∀ g, r.outcome.Live k g) ∧ r.outcome.Survives k k

end Consensus.Layers.Steps.Restart
end
