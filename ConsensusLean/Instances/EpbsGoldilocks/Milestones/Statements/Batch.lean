module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion

@[expose] public section

/-! # Reads of an honest proposal's block

`BeaconAtSix`: every ready reader has the block on its confirmed chain six delays after the slot
starts. `AwakeJoined`: a reader is awake and has joined throughout an interval. -/

namespace Consensus.EpbsGoldilocks.Batch

variable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams)

/-- Regular beacon inclusion is at the exact six-delay read, with no restriction on the
status and no batch-start readiness condition on the reader. -/
def BeaconAtSix (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  let Δ := r.1.ΔAC
  let t : Time := 4 * Δ * b.slot
  ∀ v, ReadyRead ep r v (t + 6*Δ) → ∃ status, OnChain ep r .confirmed v (t + 6*Δ) b status

/-- Every represented integer time from batch start through cutoff has an awake, joined
reader. This is the existing optimistic-read guard; it does not imply start readiness. -/
def AwakeJoined (r : (epbsSystem ep V).Run) (v : V) (a z : Time) : Prop :=
  ∀ d, a ≤ d → d ≤ z → r.1.awake v d = true ∧
    let L := localAt ep r v d
    AC.joined (Family.params L) L.node.ac d

end Consensus.EpbsGoldilocks.Batch

end
