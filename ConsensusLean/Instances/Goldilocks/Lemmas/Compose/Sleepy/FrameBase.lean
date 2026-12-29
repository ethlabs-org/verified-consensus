module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Order
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts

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

end Consensus.Goldilocks.Compose

end
