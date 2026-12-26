# From a run of today's Goldilocks to a level

On paper only: nothing here is proved or stated in Lean. Names without a path are in `Consensus.Goldilocks`; `G.` is a `Growing` version.

**The level.** A chain in which each committee member counts once, with slow and fast locks that nodes give up (`GivingUp`), nodes that restart (`Restarts`),
one proposer, limits from finality (`Framed`) and the head by a walk (`Walking`). Every feature exists, but not this combination: it needs
a head rule that walks inside the limits, with its own reading.

**Reading it off.** Start from an engine run: `Simulation.simTraceAt_simulates` gives a `GoldilocksRun`, and `Compose.G.GoldilocksACProjection`
its chain part. *Slot* `s + 1` is today's slot `s`, and slot 0 is an invented one in which all vote for genesis. *Blocks* are
`tr.HonestBlocksAt` ordered by `Anc`. *Seen* are the votes that a node processed and could resolve; its pool keeps only two votes per signer
(`AC.PoolCap`), which changes no count. The *vote* and *head* are `e.msg.head` at the node's cast, before and after the step to the
slot's proposal. The *result* is `𝒜.saved s`, *locks* are `liveLocks` of `𝒜.locks`, *root* and *allowed* are `Φ.F` and `Φ.viableTree Φ.tree`,
and a *known chain* is a block of `Σ.tree`, or one that `Σ` dropped.

| Rule of the level | Fact in the library |
| --- | --- |
| `tree` | `AncTotal`, `AncAntisymm`, given `Compose.NoCollRun` |
| `start` | none needed, by the invented slot |
| `genuine`: members only, one vote each | `AC.CommitteePAt`, `AC.CommitteeTAt` (premises); `AC.G.OneVotePerSlot` |
| `keeps`, `joined` | `AC.G.JoinedKeepsVotes`, `AC.StampStable`; `AC.castAt_spec`, `AC.G.JoinedAwake` |
| `results` | definition of `getConfirmation`; `AC.MajorityChain`, `AC.getConfirmation_eq_of_upper`. Without a majority today's result is `none`, the level's is the root |
| `writes`: slow and fast locks | `AC.updateConfirmation_locks_of_some`, `AC.mem_newLocks` |
| `writes`: giving up, moving back | `AC.mem_unlock_iff`, `AC.LocksMoveBack`, `AC.LiveLocksChain`. That a lock moves back for good: none, only per call |
| `heads`, `votes`: the walk | `AC.castAt_spec`, `AC.walkEnd_ghost`, `AC.castAt_head_anc`. That it ends as in the level: none, see below |
| `listed`, `proposes` | `AC.G.ProposerVotersAgree`, `AC.acProposal_head_eq_ghost`, `Compose.HonestBlockAccepted` |
| restarts lose results, not locks | `AC.RestartState` |
| `Good`: `arrive`, `relay`; `majority` | `Compose.G.SyncProjection` to `SyncACAt`; `AC.FaultBoundK` and `Regimes.G.CommitteeSleepy` (premises) |
| `Outage`: `stayed` | none; `Outage` in `Spec/Correct` asks for readiness over a longer look-back, which should give it |
| `Known`: `grows`, `votes` | `Store.TreeGrows`, `Store.AcceptIsFrameStep`; that a counted vote names an accepted block is `AC.SupportInTree` |
| `Known`: `root`, `finalize`, `leave` | `FG.FGParams.certified` (`final`, `leaves`) |
| `Known`: `heights` | `FG.HeightStep` |
| `Known`: `signed` | in parts: `AC.G.SourceAge`, `Compose.SourcesHeld`, `Compose.RecordIsClientRun`. With deep sources a target may be below the root instead of a lock: none |
| `Known`: `enough` | a premise of each regime |
| `Finality.Accountable` | `FG.AccountableSafety` |

**What is missing in the levels**
- A walk goes on without a majority until it reaches a viable head, and to the proposal of the current slot (`headEligible`).
- `IsViable` has one more condition: a block one height behind must extend the justified block, unless that is older.
- A new fast lock lasts longer if older fast locks are alive (`fastExpiry`); in the levels a lifetime is a number.
- Votes may be cast early, at the arrival of the proposal. With three quarters of the committee a node confirms at once (`optimisticConfirmation`).
- The output is a stored block (`latestConfirmed`) that can be older than the last result.
- Honest nodes can become faulty during a slot. The levels fix who is honest for the whole slot.
- Finality has timeouts, justified blocks and a window of pending pairs. Payloads and changing sets are levels of their own, not combined with this one.

The hardest parts are the head rule and `signed`. Recovery fails in `Framed`; today's proofs get it from more premises
(all honest nodes awake, and `Clean` in `docs/goldilocks-mapping.md`), so a level with recovery must add them.
