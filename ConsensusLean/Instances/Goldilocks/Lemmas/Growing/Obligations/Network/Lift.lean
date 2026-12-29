module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection

public section

/-! # Node-local run facts under growing faults, for the network transport

The node-local facts of a Goldilocks run that the network transport uses, for a run under growing
faults, each at a cut at which its node is honest. Each is the static fact on the prefix through
that cut's time (`Growing.GoldilocksRun.upTo`), where the node is honest throughout:

* `projAC_state_at`, `sendOrAdmit_forward_source_at`: the AC projection holds the node's AC state,
  and a send or fresh admission is an emission, a message or a block-carried vote;
* `acBlock_prev_at`, `accept_next_at`: an AC block call follows its FG acceptance at the same time;
* `sleepyServiceBefore_of_message_relay_at`: the finite Sleepy service from AC message service and
  node acceptance relay. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- The AC projection holds the AC state of a node honest at the cut. -/
theorem projAC_state_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) : tr.projAC.state y i = (tr.state y i).ac := by
  have h := Compose.projAC_state (hrun.upTo (hrun.time_nonneg i)).toLocalRun hy i
  rwa [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y (fun k hk => hrun.time_mono hk.le),
    RunTrace.upTo_state_of_le hrun.time_mono le_rfl] at h

end Consensus.Goldilocks.Obligations.Growing

end
