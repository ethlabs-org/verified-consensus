module
public import ConsensusLeanTest.Layers.Chain.Outcomes
public import ConsensusLeanTest.Layers.Node.SlowLocks
public import ConsensusLeanTest.Layers.Paper.SlowLocks
public import ConsensusLeanTest.Layers.Restart.Step

@[expose] public section

/-! # Still to be proved for the step from nodes that restart to the paper level

The first is shown once, for any way of counting, locking and proposing. -/

namespace Consensus.Layers.Restart

open Chain Node

/-- **A run with restarts is a run of the chain, with the same outcome.** -/
def RestartsFollow : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Node.Parts V B)
  (Λ : Locks V B) (r : Run P), P.keeper.Keeps Λ → r.Follows →
    r.toRun.Follows (simple P.size Λ P.ballot) ∧
      r.outcome.Refines (r.toRun.outcome (simple P.size Λ P.ballot))

/-- The keeper of slow locks keeps slow locks, through restarts. -/
def SlowKept : Prop := ∀ (V B : Type) [SemilatticeInf B] [OrderBot B] (k : Nat),
  (slowKeeper (V := V) (B := B) k).Keeps { writes := slowLocks k }

end Consensus.Layers.Restart
end
