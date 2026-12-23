module
public import Mathlib.Data.Set.Card
public import ConsensusLean.Init

public section

namespace Consensus.ProtocolBlocks.AC

/-- Two three-quarter quorums intersect outside the faulty part of the committee. -/
theorem quorums_meet {Key : Type*} [Finite Key] (C : Set Key) {N : Nat}
    {F S T : Set Key} (hN : C.ncard = N) (hS : S ⊆ C) (hT : T ⊆ C)
    (hs : 3 * N ≤ 4 * S.ncard) (ht : 3 * N ≤ 4 * T.ncard)
    (hf : 2 * (C ∩ F).ncard < C.ncard) : ∃ k, k ∈ S ∩ T ∧ k ∉ F := by
  have hC := Set.toFinite C
  have hI := Set.ncard_inter_add_ncard_union S T (hC.subset hS) (hC.subset hT)
  have hU := Set.ncard_le_ncard (Set.union_subset hS hT) hC
  obtain ⟨k, hk, hnot⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (C ∩ F).ncard < (S ∩ T).ncard by omega) (hC.inter_of_left F)
  exact ⟨k, hk, fun hF => hnot ⟨hS hk.1, hF⟩⟩

end Consensus.ProtocolBlocks.AC

end
