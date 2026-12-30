# Today's ePBS through the levels, next to the certified statement

**A clean run of today's ePBS engine is a run of the paper level**, if more than a third of the validators stay honest
(`engineRuns` in `Slots/EpbsEngine`), for the level with optimistic confirmation (`Combined/TodayEpbsQuick`). This is
proved, and so is which situations give the level good slots (`Slots/EpbsGoodObligations`), and what users see
(`Slots/EpbsShownObligations`). **From this follow the certified guarantees for the available and the stable output**,
at the certified numbers: in the sleepy and the outage situation (`engineSleepyCorrect` in `Slots/EpbsCorrect`), and in the
healthy one, there for the final output too (`engineHealthyCorrect` in `Slots/EpbsRunFinalProof`). What the certified
statement says of the final ledger on every run holds as well, however many are faulty (`engineAlways` in
`Slots/EpbsAlwaysProof`).

**The certified statement itself follows word for word** (`epbsCorrect` in `Slots/Certified`): the three situations from the
layers, and what it says of every run from the library, since the layers do not cover all of that. That the situations occur,
and good slots in them (`EpbsRegimesOccur`), follows from what the layers prove (`epbsRegimesOccur` in
`Slots/CertifiedOccurs`).

**A shorter timeout is enough**, though this is not certified. The healthy guarantees hold from a timeout of `2 fgSlots` on,
if it is at least 6 slots (`epbsHealthyCorrect` in `Slots/Certified`). The leaders for the final ledger may be in any slots,
as with leaders drawn at random, if they come in time (`epbsFinalTimely`).

**Guarantees continue after healing**, also if honest validators fall asleep then. This is the library's statement
`EpbsContinues`, which is not certified, word for word (`epbsContinues` in `Slots/EpbsContinues`).

**Users agree on blocks and on payloads**, not only on transactions: in a sleepy run, from the heal point on, and across an
outage (`usersAgree` in `Slots/EpbsAgreeProof`). This is not certified either.

**In the slot of an honest proposer both committees vote for it**: ready voters for its block, and ready members of the
payload committee YES for its payload, if that is out in time. If that committee is good too, every ready user has the
payload on its confirmed chain 10 delays after the slot starts (`honestSlots` in `Slots/EpbsHonestSlotProof`). This is not
certified ("proved, no example").

The certified statement is `EpbsCorrect` in `ConsensusLean/Instances/EpbsGoldilocks/Statements/Correct`, with its regimes
in `ConsensusLean/Spec/Correct`. This note changes nothing there.

## The certified words next to ours

| Certified | Here | State |
| --- | --- | --- |
| `StructuralValid`, no `Forgery`, no `HashCollision` | `Clean`: the same, and the quorum rule is today's in both | used |
| `Sleepy` | `EngineSleepyGood`: every slot whose votes are due before the run ends is good, and the others are few in every slot | proved |
| `Outage` | `EngineOutageGood`: an outage of the level, `Outcome.Outage k k m e` | proved |
| `Healthy` | `EngineHealthyGood`: good slots from the end of the catch-up on | proved |
| a leader of `LedOn` | `LeaderRead`: the sole honest proposer of its slot, `Outcome.onlyLeader`, if it is honest one delay into the slot, the run lasts until then, and the votes of the payload committee went round | proved |
| the regimes occur, `EpbsRegimesOccur` | `EngineOccurs`: a clean run in each situation | proved |
| the ledger read by users, `out .confirmed` | `shown`, a block and what is decided about its payload; a place that extends another gives a ledger that extends the other one, or the same (`LedgerRead`) | proved |
| `GoodSlot` | `Fed`: the payload is out, and more members say so than all others that a next voter hears of | proved (`fed_of` in `Slots/EpbsFed`) |
| `sleepySafe`, `sleepyLive`, `persists` | `EngineSleepyCorrect`; only `sleepyLive` asks for good slots | proved |
| `healthyLive`, `healedSafe` | `EngineHealthyCorrect` in `Slots/EpbsRunFinal`, for all outputs; only `healthyLive` asks for good slots | proved |
| `nested`, `finalMonotone`, `finalAccountable` of `AlwaysRun` | `EngineAlways` in `Slots/EpbsAlways`, for every clean run | proved |
| `noRepeats`, `noneInvented`, `nonFraming` of `AlwaysRun` | none: they are about messages and keys, of which the levels say nothing | not covered |
| each capability has an output, and `OptimalFaultTolerance` | none: facts about the certified setup, not about runs, and we use the same setup | not restated |

## Which premise gives what

| The level asks for | Certified premise |
| --- | --- |
| votes and blocks arrive, and payloads (`Run.Good`) | `PSync 0`; in an outage `OutageNet` before and after it |
| voters outnumber the others (`Run.OnTime`) | the condition on the HEAD committee (`SleepyIn`, `CommitteeHealthyOn`) |
| few others in every slot (`Today.FewOthers`) | the same, at the end of the run for the slot that has just begun |
| what early confirmations rest on arrives (`Quick.Arrive`) | the network only |
| votes of the payload committee go round (`Passed`) | the network only. Nothing is asked of who is in that committee |
| the payload of a slot gets the votes of the next one (`Fed`) | a good slot (`GoodSlotsOn`): its builder, its payload and its payload committee. Only liveness needs this |
| no voter gets a second block (`Mail.lone`) | one validator is selected per slot, the leader is honest until one delay into it (`hold := 1`), and no signature is forged |
| more than a third of the validators honest | the condition on all validators (`SleepyIn`, `HealthyOn`), at the end of the run |
| voters of an outage were awake before it (`Outcome.Outage`) | the longer catch-up of `Outage`, which covers the look-back |

## Our numbers

All are in message delays. In every `X` slots the certified pattern of leaders starts: one leader, or for the final
ledger four, `fgSlots` slots apart. In every `N` slots there is a good one. `k` is the number of results that lock. A
latency counts from the submission or from the heal point, whichever is later, and one more delay is for spreading the
transaction, as in the certified statement.

| Number | Certified | Here |
| --- | --- | --- |
| latency, available and stable | `4 N + 12` | same |
| latency, final | `4 (N + X + 3 fgSlots) + 3` | same |
| longest outage | `4 k - 5` | same |
| recovery after an outage | 9 | same |
| arming lag before an outage | `4 k + 6` | same |
| look-back of an outage | `8 k + 6` | same |
| catch-up | certified number `C` | same; the proofs hold for every `C` from 12 to 19 |
| look-ahead for committees | 5 | same; the proof needs 5 in an outage, 4 otherwise |

## The healthy situation

After GST a run starts in any state, with old locks and old records. `TodayEpbsQuick.Claims` speaks only of runs with
good slots from slot 0 on. For the others there is `TodayEpbsQuick.Recovers`, as Goldilocks has it: once a node holds a
lock on a block above all heights that nodes knew when the good slots began, the chain is safe and live again, and
payloads get in under the conditions of `PayloadIn` (`PayloadsReturn`). Both are proved, and so is that every healthy
run of the engine with leaders that reaches the heal point is renewed in time (`renews`, `engineRecovers` in
`Slots/EpbsRunRecoveryProof`).

What users see is safe a little later: from the first new block after the renewal on, since a node can still show an old
record until then (`OutputRecovers` in `Combined/TodayEpbsOutput`, proved in `Check/EpbsOutput`). The leaders of a
healthy run bring this block before the certified heal point. The engine is such a run at moments (`asksRead` in
`Slots/EpbsAsksRead`). So the certified guarantees hold from the certified heal point on (`Slots/EpbsHealthyProof`).

## The final ledger

**Finality is about blocks, not payloads.** A node finalizes a block with its payload still open, and the final ledger
ends with what the block itself contains. A finalized block that extends another, at any node, gives a final ledger that
extends the other one, or the same. So does what a node shows above it (`finalRead` in `Slots/EpbsAlwaysProof`). With
this the three guarantees follow from the levels:

- **Nested:** what a node shows extends its finalized block.
- **Monotone:** the finalized block of a node only climbs.
- **Accountable:** two finalized blocks that are not on one chain convict a third of the validators
  (`Finality.accountable_on`). So if two final ledgers conflict, what the two readers have seen convicts them.

**It grows** in a healthy run. Once the chain is renewed, let there be a leader, and a finality timeout later four more,
`fgSlots` slots apart. Then the block of the first of these four is final at every node that has the block of the last.
The leader before them and the timeout are the time in which the chain leaves the heights of the disturbance. On paper
this is `TodayEpbsQuick.FinalityGrows`, with the same proof as for Goldilocks. The engine meets its conditions
(`growing` in `Slots/EpbsGrowing`). The final blocks grow like this even if every payload is withheld.

**Transactions reach it through payloads.** A good slot before the four leaders has the transaction in its payload, or
builds on a payload that has it. All vote for this payload in the next slot, so the leaders build on it, and it is below
the final block (`final_payload` in `Slots/EpbsRunFinalProof`).

The three guarantees above hold whatever the network does (`engineAlways`). The certified ones hold also with a forged
signature, `nested` and `finalMonotone` even with a hash collision. `Clean` leaves such runs out.

## How a transaction gets in

Transactions travel only in payloads, so liveness depends on builders. The certified text asks for good slots: an honest
proposer, a builder that takes all available transactions, a payload that is out in time, and a payload committee whose
ready members are more than half of those that could vote.

- **The next voters take the payload**, whoever proposes the next slot, and also if nobody does (`takes_up` in
  `Check/EpbsNext`). The members who say that the payload came are more than all others that a voter hears of.
- **Users see it after the count of that slot**, 10 delays after the good one began. The good slot
  begins at most `4 N` delays after the third delay from the submission. That is `4 N + 13` in all, of which the certified
  text counts one apart, for the transaction to spread (`txLive` in `Slots/EpbsReads`).

If payloads are withheld, no transaction gets in. All that this page says of safety holds then too.

## What users see, and where ePBS differs from Goldilocks

A node shows the common part of its record and its head (`ShownRead`). After every event it shows its readers what the
level shows (`asksRead`), so what users see is safe and live by the claims of the level (`EngineShows`, proved in
`Slots/EpbsShows`). In an outage these claims are for readers: a node that has not yet acted at a time shows what it
showed before.

- **Locks count through their last slot.** At a count they stop a result, in the engine as in the level, also those that
  bind no vote any more. The head starts from them too.
- **Listed votes do not count for the head.** `outputHead` computes the votes that a voter would use, with those listed in
  a proposal, and passes them on. But the walk reads only the votes that the node itself has.
- **A count can confirm a payload that the node does not have.** The record keeps it. The head goes there only once the
  payload has come. In a good slot it has, since the voters passed it on before they voted.
- **A payload can be shown before the count.** The votes of the next slot settle it, so an early confirmation can show it 2
  delays into that slot.
- **The payload committee decides nothing that is shown.** For the head that is shown it only settles ties, and the
  record has a payload only if votes confirmed it. But it helps to decide on which payload proposers build and voters
  vote (`TodayEpbs.ready`).
