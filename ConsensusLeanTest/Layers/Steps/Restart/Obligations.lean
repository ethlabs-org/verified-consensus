module
public import ConsensusLeanTest.Layers.Steps.Chain.Outcomes
public import ConsensusLeanTest.Layers.Steps.Node.SlowLocks
public import ConsensusLeanTest.Layers.Steps.Paper.SlowLocks
public import ConsensusLeanTest.Layers.Steps.Restart.Step

@[expose] public section

/-! # Still to be proved for the step from nodes that restart to the paper level

The first is shown once, for any way of counting, locking and proposing. -/

namespace Consensus.Layers.Steps.Restart

open Chain Node

/-- **A run with restarts is a run of the chain, with the same outcome.** -/
def RestartsFollow : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Node.Parts V B)
  (locks : (Nat → Note V B) → Nat → Set B) (r : Run P), P.keeper.Keeps locks → r.Follows →
    r.toRun.Follows (simple P.size locks P.ballot) ∧
      r.outcome.Refines (r.toRun.outcome (simple P.size locks P.ballot))

/-- The keeper of slow locks keeps slow locks, through restarts. -/
def SlowKept : Prop := ∀ (V B : Type) [SemilatticeInf B] [OrderBot B] (k : Nat),
  (slowKeeper (V := V) (B := B) k).Keeps (slowLocks k)

end Consensus.Layers.Steps.Restart
end
