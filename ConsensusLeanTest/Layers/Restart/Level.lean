module
public import ConsensusLeanTest.Layers.Node.SlowLocks
public import ConsensusLeanTest.Layers.Paper.OneProposal
public import ConsensusLeanTest.Layers.Restart.Run
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Goldilocks with slow locks, with nodes that restart -/

namespace Consensus.Layers.Restart

open Chain Node

variable (V B : Type) [SemilatticeInf B] [OrderBot B]

/-- **The protocol.** -/
noncomputable def goldilocks (k : Nat) : Node.Parts V B :=
  ⟨fun _ A => A.ncard, slowKeeper k, oneProposal⟩

/-- **What is claimed**: the same as at the paper level. -/
def Claims (k : Nat) : Prop := ∀ r : Run (goldilocks V B k), r.Follows →
  r.outcome.Guarantees k k

end Consensus.Layers.Restart
end
