module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Below a split node

A node below a split node `⟨R, s⟩` (`s` not PENDING) is that node or lies below `⟨R, PENDING⟩`. -/

public section

namespace Consensus.EpbsGoldilocks

/-- A node below a split node `⟨R, s⟩` (`s` not PENDING) is that node or lies below
`⟨R, PENDING⟩`. -/
theorem extends_split_cases {n : Nat} {Φ : Frame n} {x : Node} {R : Nat} {s : Status}
    (hs : s ≠ .pending) (h : Extends Φ x ⟨R, s⟩) :
    x = ⟨R, s⟩ ∨ Extends Φ x ⟨R, .pending⟩ := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨c, hxc, hc⟩
  · exact Or.inl he.symm
  obtain ⟨B, -, hBc, hcase⟩ := hc
  rcases hcase with ⟨hcp, hR, -⟩ | ⟨hp, -⟩
  · right
    have : c = ⟨R, .pending⟩ := by
      cases c
      simp only at hcp hBc hR
      simp only [Node.mk.injEq]
      exact ⟨hBc.symm.trans hR.symm, hcp⟩
    rw [← this]; exact hxc
  · exact (hs hp).elim

end Consensus.EpbsGoldilocks

end
