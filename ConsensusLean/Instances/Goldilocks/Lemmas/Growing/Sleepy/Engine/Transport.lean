module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Simulates
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Transport
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Forwarding
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Sleepy
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.QuerySlot
import ConsensusLean.Lemmas.Model.Constant
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SentForward
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkFacts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Replay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Base
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastExpiry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Read
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.EngineRepresentation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
import ConsensusLean.Lemmas.Problem.Facts.Regimes

public section

/-! # Transport of the sleepy premises to the canonical growing trace

The engine-side premises of the finite sleepy rows under growing faults, read on the canonical
trace `simTraceAt` with the time-indexed honest keys `honestKeysAt`:

* `ready_transport_at`: an engine node ready at `t ≤ horizon` is ready at `t` in the trace, with
  honesty read at `t` (no constant-fault premise);
* `committee_faultBoundAt` (the one transport): committee η-sleepy participation for a selection
  `Sel` (`EnvPoint.CommitteeSleepyOn`, look-ahead `W ≥ 5Δ`) gives, at every `t ∈ [max a 0, b]`,
  `b ≤ horizon`, the count among the keys selected at `t` charged at `d = min (t + 5Δ) b`;
* `committee_bounds_at`: with the slot committees the selections (`hK`), the committee count
  shapes `CommitteeBoundsFrom σ₀` through `b`;
* `sleepy_bounds_at`: the L0 sleepy budget with look-ahead `5Δ` on `[a, b]`
  (`EnvPoint.SleepyOn` on the view retained through `lookAhead (5Δ) t`) gives the population count
  `FaultBoundAt t d` (the `Sel = univ`, `η = 0` instance of `committee_faultBoundAt`), hence the
  count shapes `SleepyBoundsFrom σ₀` through `b`, for the slots whose slot point `t_s + Δ` is at
  or after `a`.

The finite service comes from `sleepyServiceBefore_of_syncUntil_at`. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation
open Shape Generic
open Consensus.Model (pubOf)

section GoldilocksReady

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **Engine readiness under growing faults.** An engine node ready at `t ≤ horizon` is ready
at `t` in the canonical trace: its key is honest at `t` and awake throughout the catch-up window.
The validity premise supplies the canonical run map. -/
theorem ready_transport_at (hv : rho.ExecutionValid) {c : Time} {v : V} {t : Time}
    (hth : t ≤ rho.horizon) (hr : rho.point.Ready c v t) :
    Regimes.Growing.ReadyAt (simTraceAt S rho hn) (honestKeysAt S rho) c (rho.ownKey v) t := by
  simpa only [Regimes.Growing.ReadyAt, Model.Run.ownKey, goldilocksRunMap_validator,
    goldilocksRunMap_trace, goldilocksRunMap_honest] using
    (goldilocksRunMap S rho hn hv).readyAt hth hr

end GoldilocksReady

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

end Consensus.Goldilocks.Obligations.Growing

end
