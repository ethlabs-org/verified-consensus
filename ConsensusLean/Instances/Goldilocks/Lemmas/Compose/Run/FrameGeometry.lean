module
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants

public section

/-! # Honest-store geometry over any AC

The node cut law identifies the actual FG stores with the FG projection. Store ancestry and
height facts then need only an `FGLocalRun` of that projection; no concrete AC law is used. -/

namespace Consensus.Goldilocks.Compose.FrameGeometry

variable {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)}
  {sg : A.Msg → Fin P.n} {tr : RunTrace A}

/-- The FG projection and the node have the same honest stores. -/
theorem store_eq {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} (hy : y ∈ H) (i : Nat) :
    tr.projFG.store y i = (tr.state y i).fg := by
  change (tr.projFG.state y i).1 = _
  rw [projFG_state hr hy i]

/-- An honest node's tree contributes to the honest-block universe. -/
theorem fg_tree_subset_honest {y : Fin P.n} (hy : y ∈ H) (i : Nat) :
    (tr.state y i).fg.tree ⊆ tr.HonestBlocks H := fun _ hB => ⟨y, hy, i, hB⟩

/-- Ancestry in the honest-block universe lifts below a held block. -/
theorem honest_held_anc {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    (hf : FGLocalRun A.genesisPayload H (tr.HonestBlocks H) tr.projFG)
    {y : Fin P.n} (hy : y ∈ H) {i : Nat} {B W : A.Blk}
    (h : Anc (tr.HonestBlocks H) B W) (hW : W ∈ (tr.state y i).fg.tree) :
    (tr.state y i).fg.Anc B W := by
  rw [← store_eq hr hy i] at hW ⊢
  exact Store.anc_of_U hf hy h hW

/-- Height is monotone along ancestry, with constant entries on height plateaus. -/
theorem honest_held_height {ini} (hr : Node.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} (hy : y ∈ H) {i : Nat} {B W : A.Blk}
    (h : (tr.state y i).fg.Anc B W) :
    ((tr.state y i).fg.σ B.root).h ≤ ((tr.state y i).fg.σ W.root).h ∧
      (((tr.state y i).fg.σ W.root).h = ((tr.state y i).fg.σ B.root).h →
        ((tr.state y i).fg.σ W.root).Th = ((tr.state y i).fg.σ B.root).Th) := by
  have hR := fg_reachable hr hy i
  exact ⟨Healing.h_le_of_store_anc hR h,
    fun he => Healing.Th_eq_of_anc hR h he⟩

end Consensus.Goldilocks.Compose.FrameGeometry

end
