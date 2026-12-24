module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FrameGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance

public section

/-! # Goldilocks under `Sleepy`: the honest-store vocabulary of the frame geometry

The FG projection supplies the ancestry and heights of held blocks. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-! ### The FG projection of a run -/

/-- The FG projection of a Goldilocks run is an FG local run inside the honest blocks. -/
theorem projFG_localRun {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) :
    FGLocalRun (goldilocksNode sp).genesisPayload H (tr.HonestBlocks H) tr.projFG :=
  fg_projection_from (fun y _ => requirements_from sp (hrun.vstart y)) hrun.genesis_root_ok
    hrun.toLocalRun hnc

/-- The tree of an honest node is among the honest blocks. -/
theorem fg_tree_subset_honest {y : Fin sp.n} (hy : y ∈ H) (i : Nat) :
    (tr.state y i).fg.tree ⊆ tr.HonestBlocks H :=
  FrameGeometry.fg_tree_subset_honest hy i

/-- Ancestry inside the honest blocks below a held block is ancestry in the holder's store. -/
theorem honest_held_anc {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {A W : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : Anc (tr.HonestBlocks H) A W) (hW : W ∈ (tr.state y i).fg.tree) :
    (tr.state y i).fg.Anc A W :=
  FrameGeometry.honest_held_anc hrun.toLocalRun (projFG_localRun hrun hnc) hy h hW

/-- State heights do not decrease along ancestry in an honest store, and equal heights have equal
`Th`. -/
theorem honest_held_height {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (_hnc : NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {A W : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : (tr.state y i).fg.Anc A W) :
    ((tr.state y i).fg.σ A.root).h ≤ ((tr.state y i).fg.σ W.root).h ∧
      (((tr.state y i).fg.σ W.root).h = ((tr.state y i).fg.σ A.root).h →
        ((tr.state y i).fg.σ W.root).Th = ((tr.state y i).fg.σ A.root).Th) :=
  FrameGeometry.honest_held_height hrun.toLocalRun hy h

end Consensus.Goldilocks.Compose

end
