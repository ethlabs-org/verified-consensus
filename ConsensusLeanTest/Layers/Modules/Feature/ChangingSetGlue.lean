module
public import ConsensusLeanTest.Layers.Modules.Feature.ChangingSetObligations
public import ConsensusLeanTest.Layers.Modules.Feature.FinalityObligations

public section

/-! # A fixed set is a set that does not change -/

namespace Consensus.Layers.Modules.Finality

theorem accountable_of_changing (h : AccountableChanging) : Accountable := by
  intro V B _ _ f hf b b' p p' hb hb' hne
  have q : ∀ votes p, TwoThirds votes p → Quorum (fun _ : B => (Set.univ : Set V)) votes p :=
    fun votes p h => by simpa [Quorum, TwoThirds, Set.ncard_univ] using h
  obtain ⟨T, T', -, h⟩ := h V B f (fun _ => Set.univ) ⟨hf.tree,
    fun b h h1 h2 => let ⟨T, h3, h4⟩ := hf.leave b h h1 h2; ⟨T, h3, q _ _ h4⟩,
    fun b h T h1 => let ⟨h2, h3, h4, h5, h6⟩ := hf.finalize b h T h1
      ⟨h2, h3, h4, q _ _ h5, q _ _ h6⟩⟩ b b' p p' hb hb' hne
  simp only [Set.union_self, Set.inter_self, Set.ncard_univ, Set.mem_univ, true_and] at h
  omega

end Consensus.Layers.Modules.Finality
end
