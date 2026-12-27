module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice

/-! # The merged status split

Participation comes from all held ballots, not just resolved positives for the chosen root. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {α : Type}

/-- A selected FULL child lies in the walk domain, regardless of which batch or tie decided it. -/
theorem chooseStatus_full_mem_domain {Φ : Frame n} {s B ptc dom signed digest votes}
    (h : chooseStatus Φ s B votes ptc dom signed digest = .full) : dom ⟨B.root, .full⟩ := by
  classical
  by_contra hn
  simp [chooseStatus, ForkChoice.olderStatus, hn] at h
  split_ifs at h

end Consensus.EpbsGoldilocks

end
