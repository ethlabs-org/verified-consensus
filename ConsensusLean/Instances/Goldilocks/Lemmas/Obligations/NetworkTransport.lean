module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Forwarding
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationQueue
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SentForward
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Core
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.DeadlineWake
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OwnReleaseProcessing
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Run
public import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.Constant

public section

/-! # Network transport for the concrete publisher/simulation adapter

The full transports of the engine network to the node service premises are not stated here and
are not premises of `MeetsObligations`.
The trace parameters remain independent here. `Setup.params` gives protocol delay Δp = Δe: the
engine holds an object strictly before `a + Δe` (by `a + Δe − 1`), which is the node's strict
deadline `a + Δp`. Standalone attestations (`isFGAtt`) are the slow messages: in the healthy regime
they arrive strictly before `Δ_F = slowDelay·Δ` (`CommLog.SlowWithin`), the attestation delay of the
protocol's proofs.
Every other object (blocks, votes, forwarding and vote-forwarding wrappers) is served strictly
before the bound `Δ`.
A full transport would include message, block, acceptance-relay and attestation service. Receipt
alone proves none of the acceptance-relay fields. The finite services up to a synchronous horizon
are proved under growing faults (`Growing/Obligations/Network`); full GST remains separate.
-/

namespace Consensus.Goldilocks.Obligations
open AsChainShape Simulation

open Shape Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)

/-- The slow messages of the engine log are the FG attestations (`isFGAtt`). -/
theorem log_slow_iff {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
    (rho : Model.Run (compiled (goldilocks S)) E) (o : Wire (Fintype.card V) S.vote) :
    rho.log.slow o ↔ isFGAtt o := Iff.rfl

/-- A standalone attestation is an attestation. -/
theorem isFGAtt_attObj {binding : VoteBinding} {n : Nat} (a : FG.Att n) :
    isFGAtt (attObj (binding := binding) a) := by
  simp [isFGAtt, IsAttObj, attObj]

end Consensus.Goldilocks.Obligations
