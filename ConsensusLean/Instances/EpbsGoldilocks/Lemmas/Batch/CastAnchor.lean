module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame

/-! # Refined comparability in a cast's frame

Comparability of two nodes in the honest tree carries into the erased frame of a store of honest
blocks that holds both (`runExtends_to_frame`), as in the frame of an honest cast. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Refined comparability in the honest tree carries into a cast's frame. -/
theorem comparable_into_frame (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {L : Family.Local ep (Model.pubOf r.1)}
    {st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))}
    {acp₀ : Header (Fintype.card V)} (hr : st.Reachable acp₀) (hsub : st.tree ⊆ HonestBlocks r)
    {x y : Node} (hx : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = x.root)
    (hy : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = y.root) (h : NodesComparable r x y) :
    Extends (eraseFrame st.toFrame) x y ∨ Extends (eraseFrame st.toFrame) y x := by
  obtain ⟨_, ⟨X, hX, rfl⟩, hXr⟩ := hx
  obtain ⟨_, ⟨Y, hY, rfl⟩, hYr⟩ := hy
  rcases nodesComparable_iff.mp h with h | h
  · exact Or.inl (runExtends_to_frame hv hnc hr hsub ⟨X, hX, hXr⟩ ⟨Y, hY, hYr⟩ h)
  · exact Or.inr (runExtends_to_frame hv hnc hr hsub ⟨Y, hY, hYr⟩ ⟨X, hX, hXr⟩ h)

end Consensus.EpbsGoldilocks

end
