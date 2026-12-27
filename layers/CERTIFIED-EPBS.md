# Today's ePBS through the levels, next to the certified statement

**A clean run of today's ePBS engine is a run of the paper level** (`engineRuns` in `Slots/EpbsEngine`), for the level
with optimistic confirmation (`Combined/TodayEpbsQuick`). This is proved, and so are both ends: which situations give
the level good slots (`Slots/EpbsGoodObligations`), and that users see what the level shows (`Slots/EpbsShows`). The
last step is only stated so far: from there to the ledgers and transactions of the certified words. Until it is proved,
nothing here promises a certified guarantee.

The certified statement is `EpbsCorrect` in `ConsensusLean/Instances/EpbsGoldilocks/Statements/Correct`, with its regimes
in `ConsensusLean/Spec/Correct`. This note changes nothing there.

## The certified words next to ours

| Certified | Here | State |
| --- | --- | --- |
| `StructuralValid`, no `Forgery`, no `HashCollision` | `Clean`, with one condition more: at least two members in a HEAD committee | used |
| `Sleepy` | `EngineSleepyGood`: every slot is good, and the others are few in every slot | proved |
| `Outage` | `EngineOutageGood`: an outage of the level, `Outcome.Outage k k m e` | proved |
| `Healthy` | `EngineHealthyGood`: good slots from the end of the catch-up on | proved |
| a leader of `LedOn` | `LeaderRead`: the sole honest proposer of its slot, `Outcome.onlyLeader` | proved |
| the regimes occur, `EpbsRegimesOccur` | `EngineOccurs`: a clean run in each situation | proved |
| the ledger read by users, `out .confirmed` | `shown`, a block and what is decided about its payload; the ledger follows from it (`LedgerRead`) | stated |
| `sleepySafe`, `sleepyLive`, `persists` | `EngineSleepyCorrect` | stated; `persists` is proved from `LedgerRead` (`Slots/EpbsPersists`) |
| `healthyLive`, `healedSafe` | `EngineRecovers`: by the certified heal point the level is safe and live again, for what nodes confirm | proved, but **missing for what users see** (below) |
| `AlwaysRun` | none | not part of this piece |

## Which premise gives what

| The level asks for | Certified premise |
| --- | --- |
| votes and blocks arrive, and payloads (`Run.Good`) | `PSync 0`; in an outage `OutageNet` before and after it |
| voters outnumber the others (`Run.OnTime`) | the condition on the HEAD committee (`CommitteeSleepyOn`, `CommitteeHealthyOn`) |
| few others in every slot (`Today.FewOthers`) | the same, at the end of the run for the slot that has just begun |
| what early confirmations rest on arrives (`Quick.Arrive`) | the network only |
| votes of the payload committee go round (`Passed`) | the network only. Nothing is asked of who is in that committee |
| no voter gets a second block (`Mail.lone`) | one validator is selected per slot, the leader is honest until one delay into it (`hold := 1`), and no signature is forged |
| more than a third of the validators honest | the condition on all validators (`SleepyOn`, `EtaSleepyOn`, `HealthyOn`), at the end of the run |
| voters of an outage were awake before it (`Outcome.Outage`) | the longer catch-up of `Outage`, which covers the look-back |

## Our numbers

All are in message delays. `X` is the longest gap in slots between leaders, and `k` the number of results that lock.

| Number | Certified | Here |
| --- | --- | --- |
| latency, available and stable | `4 X + 6` | **`4 X + 9`** |
| longest outage | `4 k - 5` | same |
| recovery after an outage | 9 | same |
| arming lag before an outage | `4 k + 6` | same |
| look-back of an outage | `12 k + 7` | same |
| catch-up | 19 | same |
| look-ahead for committees | 5 | same; the proof needs 4 |

## What is missing for the healthy situation

After GST a run starts in any state, with old locks and old records. `TodayEpbsQuick.Claims` speaks only of runs with
good slots from slot 0 on. For the others there is `TodayEpbsQuick.Recovers`, as Goldilocks has it: once a node holds a
lock on a block above all heights that nodes knew when the good slots began, the chain is safe and live again, and
payloads get in (`PayloadsReturn`). Both are proved, and so is that every healthy run of the engine with leaders is
renewed in time (`engineRenews`, `engineRecovers` in `Slots/EpbsRunRecoveryProof`). What users see recovers too, at
every moment (`OutputRecovers` in `Combined/TodayEpbsOutput`, proved in `Check/EpbsOutput`). The engine is such a run at
moments (`asksRead` in `Slots/EpbsAsksRead`). Still missing are the certified words for this, `EngineHealedSafe` and
`EngineHealthyLive` in `Slots/EpbsHealthy`: they need the step from the place that is shown to the ledger that users
read. The final ledger grows only in healthy runs, so it waits for this.

## What users see, and where ePBS differs from Goldilocks

A node shows the common part of its record and its head (`ShownRead`). After every event the engine is as the level says
(`asksRead`), so what users see is safe and live by the claims of the level (`EngineShows`, proved in `Slots/EpbsShows`).
In an outage these claims are for readers: a node that has not yet acted at a time shows what it showed before.

- **Locks count through their last slot.** At a count they stop a result, in the engine as in the level, also those that
  bind no vote any more. The head starts from them too.
- **Listed votes do not count for the head.** `outputHead` computes the votes that a voter would use, with those listed in
  a proposal, and passes them on. But the walk reads only the votes that the node itself has.
- **A count can confirm a payload that the node does not have.** The record keeps it. The head goes there only once the
  payload has come. In a good slot it has, since the voters passed it on before they voted.
- **A payload can be shown before the count.** The votes of the next slot settle it, so an early confirmation can show it 2
  delays into that slot.
- **The payload committee decides nothing that is shown.** It only settles ties for the head. The record has a payload only
  if votes confirmed it.
