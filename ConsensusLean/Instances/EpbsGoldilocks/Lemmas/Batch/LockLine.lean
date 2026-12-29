module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # The held ballots of a pool view

A held ballot of the view of a slot is a pool entry of that slot. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- A held ballot of a pool view is a pool entry of that slot. -/
theorem mem_headView_held {s : Nat} {cut : ETime} {a : HeadVote sp.n}
    (h : a ∈ (A.headView Φ s cut).held) : ∃ u, (a, u) ∈ A.heads ∧ a.slot = s := by
  obtain ⟨u, hu, hs, -⟩ := mem_read_held.mp h
  exact ⟨u, hu, hs⟩

end Consensus.EpbsGoldilocks.AC

end
