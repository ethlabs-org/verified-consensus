# The layered proof next to the certified statement

**Today's engine has the certified guarantees of the sleepy, the outage and the healthy situation, and the proof goes
through the layers.** This holds for all its ledgers, with optimistic confirmation on, as in the default `Setup`, or off
(`engineComplete` in `Slots/TodayRunFinalProof`), at the certified numbers. The certified statement is
`GoldilocksCorrect` in `ConsensusLean/Instances/Goldilocks/Statements/Correct`, with its regimes in
`ConsensusLean/Spec/Correct`. This note changes nothing there.

**So this promises nothing new about today's engine.** On the runs that it covers it says what the certified statement
says. What is new is the proof, which goes through the levels of the layered model.

## What is covered

| Certified guarantee | Here |
| --- | --- |
| `sleepySafe`: ready readers agree and never roll back | same |
| `sleepyLive`: transactions get in | same |
| `persists`: what a ready node read before an outage stays | same |
| `healthyLive`: transactions get in after the heal point | same for all three ledgers |
| `healedSafe`: ready readers are safe after the heal point | same |
| `nested`: the final ledger is a prefix of the stable one, and that of the available one | same |
| `finalMonotone`: an honest node takes nothing back from its final ledger | same |
| `finalAccountable`: conflicting final ledgers convict a third of the validators | same |

The last three hold on every clean run, whatever the network does (`engineAlways` in `Slots/TodayRunAlwaysProof`). For
`finalAccountable` the chains that the two readers have are evidence enough (`Finality.accountable_on`).

The regimes and the conditions on leaders are the certified ones, `Sleepy`, `Outage`, `Healthy` and `LedOn`, at the
certified numbers, `goldilocksSleepyAdvert` and `goldilocksAdvert`. As in the certified statement, the sleepy and the
outage guarantees hold at every stock setup and for every gap between leaders (`engineSleepyCorrect`). Only the healthy
ones need `ContractAssumptions`. They are proved from less, the library's `HealthyAssumptions`: any pattern of leaders that
leaves every height before its timeout, so with leaders close to each other a timeout of little more than one round of
votes is enough (`goldilocksHealthyCorrect` in `Slots/Certified`). For the final ledger the leaders may also be in other
slots in each window (`goldilocksFinalTimely`). The runs are those of the certified family (`goldilocksFamily_eq`). Both sides leave
out runs with a forged signature or a hash collision, and both ask for the stock quorum.

**The certified statement follows word for word** (`goldilocksCorrect` in `Slots/Certified`), with committees of any size.
What it says of every run is taken from the library there, since the layers do not cover all of it.

**Guarantees continue after healing**, also if honest validators fall asleep then. This is the library's statement
`GoldilocksContinues`, which is not certified, word for word (`goldilocksContinues` in `Slots/TodayRunContinues`).

**Not covered:**

- **`AlwaysRun` on runs with a forged signature.** There the certified proof still gives the last three guarantees of the
  table, and `nested` and `finalMonotone` also with a hash collision. `engineAlways` says nothing of such runs.
- **The other three of `AlwaysRun`.** They are about messages and keys, and no level says anything of them: no transaction
  is repeated (`noRepeats`) or invented (`noneInvented`), and honest validators are not convicted (`nonFraming`). The
  library proves them without any level, so a second proof would show nothing about the levels.

**The situations occur** (`engineSleepyOccurs` and `engineOccurs` in `Slots/TodayRunOccurs`). For every stock setup there
is a clean run of each kind, among any validators that are enough for the fractions. The runs come from the certified
`GoldilocksRegimesOccur`. In the sleepy and the healthy one a transaction falls due, in the healthy one two users can also
be compared after the heal point, and in the one with an outage somebody can read before and after it.
**That statement follows from the layers too** (`goldilocksRegimesOccur` in `Slots/CertifiedOccurs`): the runs are the library's, and the
sleepy liveness that the outage runs need is the layers'. For a changing validator set `goldilocks_occurs_of` in
`Slots/ChangingOccurs` does the same, given the sleepy guarantees.

## Our numbers

All are in message delays. `X` is the longest gap in slots between the leaders that `LedOn` asks for, and `k` the number
of results that lock.

| Number | Certified | Here |
| --- | --- | --- |
| latency, available and stable | `4 X + 6` | same |
| latency, final (`m` is `finalSlots`) | `4 (X + 3 m) + 1` | same |
| longest outage | `4 k - 5` | same |
| recovery after an outage | 9 | same |
| arming lag before an outage | `4 k + 6` | same |
| look-back of an outage | `8 k + 6` | same |
| catch-up | certified number `C` | same; the proofs hold for every `C` from 12 to 19 |
| heal point | from `goldilocksAdvert` | same |

**How the latency adds up.** One delay after the submission, or after the heal point if that is later, every honest
leader has the transaction. The slot of the next leader starts at most `4 X` delays after that (`brings`). Its block is
confirmed when its slot is counted, 6 delays after the slot began (`Slots/SleepyInclusion` says this
of the block itself, in a sleepy run and after healing). The final ledger waits instead for the last of four
leaders, `12 m` delays after the first, and one delay more until that leader's block has arrived.

## What the proof never uses

This is about `Sleepy` and `Outage`. `Healthy` has not been gone through in this way.

**Read off the finished proof:**

- **The population condition counts only at the end of the run.** There it gives that more than a third of the
  validators are honest, which finality needs. At all other times, only the condition on committees is used.
- **Its look-ahead is not used.**
- **Of the committees during an outage, only the one of the current slot counts** (`outage_world`).
  The condition is also there for all committees within the look-back.
- **No bound on offenders is needed**, for safety, for progress, or after an outage. Only that there is always a head
  needs one, and the certified guarantees do not speak of that.
- **Transactions need to arrive on time only for liveness**, not for safety or for `persists`.
- **Nothing about slow messages** is used. These two regimes do not promise it either.

**These numbers could be smaller for this proof.** The first two are read off `outage_world`: the proofs use no more of the
certified wait and look-back, with optimistic confirmation on or off. No theorem states the guarantee at the smaller
numbers yet. The other two are arithmetic by hand:

| Number | Certified | This proof needs |
| --- | --- | --- |
| look-back of an outage | `8 k + 6` | `8 k - 3` |
| arming lag | `4 k + 6` | `4 k + 2` |
| look-ahead for committees | 5 | 5 in an outage, 4 otherwise |
| catch-up | `C` | 11 for readers, 6 for members, 4 for leaders |

The outage length `4 k - 5` and the recovery time 9 have no slack in this proof.

The rest of this section is about the proof with optimistic confirmation off. With it on, the proof also uses the
condition on committees at the last moment of the run (`few_reached`), and it was not gone through for the other numbers.

That this proof does not use a premise does not show that the certified theorem holds without it. The final ledger grows
only in a healthy run, and that proof does use the slow messages.

## Where the level asks for more than the regimes

**The others must be few in every slot**, for the output to survive an outage (`Today.FewOthers`). The regimes give this
only up to the end of the run. So the proof cuts the run off after its last slot (`Check/TodayCallsOutage`), where no
more blocks arrive. With optimistic confirmation on it leaves out the others whose vote reaches nobody
(`Check/NodesTrim`, `few_reached`). By an argument on paper, few others during the outage are enough. To state it so, the level needs a
new rule for runs: that voters and others are disjoint members of the committee.
