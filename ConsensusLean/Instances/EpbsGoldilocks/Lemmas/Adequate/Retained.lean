module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders

public section

namespace Consensus.EpbsGoldilocks

open Model Family Wire

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- Away from the reserved genesis root, a retained AC header is an actual wire proposal. -/
theorem retained_wireProposal (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)} {u : Time}
    (hB : (B, u) ∈ (Reads.atCut r v i).node.ac.blocks) (hg : B.root ≠ ep.genesisRoot) :
    WireProposal ep r B := by
  have h := seenFrom_atCut r v i
  obtain ⟨x, hx, src⟩ := h.2.2.2 (B,u) hB (Or.inr hg)
  obtain ⟨w, t, o, ho, hp⟩ := h.1 x hx
  exact ⟨w, t, o, ho, x, hp, src⟩

/-- Every header in the accepted FG store is retained by AC, with payment evidence erased. -/
theorem eraseBlock_mem_retained (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v i).node.fg.tree) :
    eraseBlock B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst := by
  have hm := (store_header_retained r v i B).mp hB
  rwa [header_erased r v i B hm]

/-- Away from genesis, the erased FG store consists of admitted wire proposals. -/
theorem fg_wireProposal (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)}
    (hB : B ∈ eraseBlock '' (Reads.atCut r v i).node.fg.tree) (hg : B.root ≠ ep.genesisRoot) :
    WireProposal ep r B := by
  obtain ⟨D, hD, rfl⟩ := hB
  obtain ⟨⟨C, u⟩, hu, hC⟩ := List.mem_map.mp (eraseBlock_mem_retained r v i hD)
  cases hC
  exact retained_wireProposal r v i hu hg

end Consensus.EpbsGoldilocks

end
