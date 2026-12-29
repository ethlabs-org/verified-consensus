module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Prefix
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Always
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReadTransport
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Accountable
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.TraceDefs

public section

/-! # Engine final accountability under growing faults

The R.7 engine transport (compatible reads and the conviction arithmetic `convicted_count`)
under growing faults, without a constant-fault premise. Each reader is honest at its own engine
cut and read at its mapped trace cut, which is a read point of the prefix through its engine cut
time; compatibility is read inside the blocks held while honest.

* `finalAccountable_readPoint`: the node-level G1.3 argument for two readers, each honest at a
  time `t ≥ 0` no earlier than every cut before its read: each reader's finalized chain comes from
  the static FG store on its own prefix run, with the blocks held while honest as the common
  coherent universe;
* `read_finalized_at`: the finalized engine read is the chain of the trace state's finalized tip;
* `compatible_reads_at`: compatible tips inside the blocks held while honest give prefix-related
  finalized reads. -/

namespace Consensus.Goldilocks.Simulation

open AsChainShape Blocks Shape
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- The tree of a node honest at its engine cut is reachable at the mapped cut and inside the
blocks held while honest. -/
theorem held_tree_at (hv : rho.ExecutionValid) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) (hh : v ∉ rho.faultyAt (rho.cutTime i)) :
    ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.Reachable
        (goldilocksNode (S.params (pubOf E) hn)).genesisPayload ∧
      ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.tree ⊆
        (simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho) := by
  obtain ⟨hrun, hy, hs⟩ := prefix_reader_at S rho hn hv hi hh
  refine ⟨hs _ ▸ Compose.fg_reachable hrun.toLocalRun hy (cutMap S rho hn i), fun B hB => ?_⟩
  exact ⟨_, _, _, (cutTime_bounds S rho hv hi).1, cutMap_time_le S rho hn hv hi, hy, hB⟩

end Consensus.Goldilocks.Simulation

end
