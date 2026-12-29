module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Inclusion
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Reads
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Lemmas.Tactic.Linarith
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
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers

public section

/-! # Growing-fault confirmed queries: producer slot and payload projection

The confirmed-chain suppliers for a `ConfirmedQueryAt`, on the canonical growing trace:

* `confirmed_ready_mono_at`, `confirmed_duration_supply_at`: readiness at a smaller duration;
* `ConfirmedProducerSlotAt`, `confirmed_query_slot_at`: the recurrence selects a slot whose
  proposer is ready at the slot time and still honest `hold = Δ` later (`HonestReadyIn` reads it
  at `lookAhead Δ`, which `honestKeysAt` also clamps at the horizon);
* `confirmed_slot_event_at`, `proposal_accepted_at`, `proposesAt_designated_at`: the slot's
  actual proposal, its own acceptance, and its proposer's designation;
* `confirmed_payload_projection_at`: coverage of a confirmed proposal at every ready read at the
  deadline is the engine payload obligation. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation Obligations
open Blocks Shape

variable (S : Setup) (L : Contract ProgressReq) (V : Type) [Fintype V] [DecidableEq V]

/-- A slot selected by the recurrence: after the query, its proposal margin `6Δ` before the
deadline, its proposer ready at the slot time with the query's duration and still honest `Δ`
later. -/
structure ConfirmedProducerSlotAt (Q : ConfirmedQueryAt S L V) where
  slot : Nat
  positive : 1 ≤ slot
  fresh : Q.query < Q.params.ts slot
  margin : Q.params.ts slot + 6 * Q.params.Δ ≤ Q.deadline
  ready : Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration
    (runProposer S Q.run.2 Q.hn slot) (Q.params.ts slot)
  hold : runProposer S Q.run.2 Q.hn slot ∈
    Q.keys (Q.params.ts slot + Regimes.Growing.hold Q.params)

/-- Recurrence/grid selection after an explicit readiness start, at the exact readiness
duration, with the proposer's hold. -/
theorem confirmed_query_slot_at (hL : SleepyNumbers S L) (Q : ConfirmedQueryAt S L V) {ready : Time}
    (hprogress : (Sys (goldilocks S) V).prog
      (shapeProgress (goldilocks S) V) L
      Q.cap Q.index ready Q.run.2.horizon Q.run)
    (hquery : max ready 0 ≤ Q.query) : Nonempty (ConfirmedProducerSlotAt S L V Q) := by
  obtain ⟨s, hs1, hlo, hmargin, -, htsh, hR, hH⟩ := nonfinal_query_slot S hL V Q.run Q.hn
    Q.nonfinal Q.index Q.bounded hprogress hquery
  have hnode := ready_transport_at S Q.run.2 Q.hn Q.valid htsh hR
  have hkey : Q.run.2.ownKey (Q.run.2.key (runProposer S Q.run.2 Q.hn s)) =
      runProposer S Q.run.2 Q.hn s := Q.run.2.key.symm_apply_apply _
  rw [hkey] at hnode
  have hhold : runProposer S Q.run.2 Q.hn s ∈
      Q.keys (Q.params.ts s + Regimes.Growing.hold Q.params) := by
    rw [mem_honestKeysAt_iff S Q.run.2]
    exact hH
  exact ⟨⟨s, hs1, hlo, hmargin, hnode, hhold⟩⟩

end Consensus.Goldilocks.Obligations.Growing

end
