module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain

/-! # An honest proposal is above an older fast lock's beacon

`OlderFastBeaconCarryHigh` (D1's FastLocks.lean; stock `RegularTransfer.lean:244`,
`regular_later_heads_at`, second clause) from the proposer walk's covers: the cover
`ProposerStatusCover` of a node of any status gives `RunExtends r x ⟨b, PENDING⟩`
(`runExtends_of_proposerStatusCover`), and a refined path from a node to `b`'s PENDING node starts
at an honest block of the node's root that is an honest ancestor of `b`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A refined path from `x` to a beacon `C`'s node starts at a block of `x`'s root below `C`. -/
theorem anc_of_extends_to {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {C : Beacon n} (hC : C ∈ Φ.tree)
    {x : Node} {i : Status} (h : Extends Φ x ⟨C.root, i⟩) :
    ∃ L ∈ Φ.tree, L.root = x.root ∧ Φ.Anc L C := by
  rcases Relation.ReflTransGen.cases_head h with hx | ⟨y, hxy, hy⟩
  · exact ⟨C, hC, by rw [hx], .refl⟩
  · obtain ⟨A, hA, hAr, -⟩ := hxy
    have hx : x = ⟨A.root, x.status⟩ := by cases x; simp only at hAr ⊢; rw [hAr]
    rw [hx] at h
    obtain ⟨D, hD, hDr, hAD⟩ := anc_of_extends hRoot hA h
    obtain rfl : D = C := hRoot hD hC hDr
    exact ⟨A, hA, hAr, hAD⟩

end Consensus.EpbsGoldilocks

end
