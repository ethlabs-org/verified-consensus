# The layered proof next to the certified statement

**Today's engine has the certified guarantees of the sleepy, the outage and the healthy situation, and the proof goes
through the layers.** This holds for all its ledgers, with optimistic confirmation on, as in the default `Setup`, or off
(`engineComplete` in `Slots/TodayRunFinalProof`). One number is worse: the latency is 3 delays longer. The certified
statement is `GoldilocksCorrect` in `ConsensusLean/Instances/Goldilocks/Statements/Correct`, with its regimes in
`ConsensusLean/Spec/Correct`. This note changes nothing there.

**So this promises nothing new about today's engine.** On the runs that it covers it is weaker than the certified
statement. What is new is the proof, which goes through the levels of the layered model.

## What is covered

| Certified guarantee | Here |
| --- | --- |
| `sleepySafe`: ready readers agree and never roll back | same |
| `sleepyLive`: transactions get in | same, with the longer latency |
| `persists`: what a ready node read before an outage stays | same |
| `healthyLive`: transactions get in after the heal point | same for all three ledgers, with the longer latency |
| `healedSafe`: ready readers are safe after the heal point | same |
| `nested`: the final ledger is a prefix of the stable one, and that of the available one | same |
| `finalMonotone`: an honest node takes nothing back from its final ledger | same |
| `finalAccountable`: conflicting final ledgers convict a third of the validators | same |

The last three hold on every clean run, whatever the network does (`engineAlways` in `Slots/TodayRunAlwaysProof`). For
`finalAccountable` the chains that the two readers have are evidence enough (`Finality.accountable_on`).

The regimes and the conditions on leaders are the certified ones, `Sleepy`, `Outage`, `Healthy` and `LedOn`, with
`ourSleepyAdvert` in place of `goldilocksSleepyAdvert`, and `ourAdvert` in place of `goldilocksAdvert`. They differ only
in the latency. As in the certified statement, the sleepy and the outage guarantees hold at every stock setup and for
every gap between leaders (`engineSleepyCorrect`). Only the healthy ones need `ContractAssumptions`. The runs are those of the certified
family (`goldilocksFamily_eq`). Both sides leave out runs with a forged signature or a hash collision, and both ask for
the stock quorum.

**Not covered:**

- **Committees of a single member**, with optimistic confirmation on (`Clean.many`, `layers/OPTIMISTIC.md`).
- **`AlwaysRun` on runs with a forged signature.** There the certified proof still gives the last three guarantees of the
  table, and `nested` and `finalMonotone` also with a hash collision. `engineAlways` says nothing of such runs.
- **The other three of `AlwaysRun`.** They are about messages and keys, and no level says anything of them: no transaction
  is repeated (`noRepeats`) or invented (`noneInvented`), and honest validators are not convicted (`nonFraming`). The
  library proves them without any level, so a second proof would show nothing about the levels.

**The situations occur** (`engineSleepyOccurs` and `engineOccurs` in `Slots/TodayRunOccurs`). For every stock setup,
with optimistic confirmation on only if committees have at least two members, there is a clean run of each kind, among
any validators that are enough for the fractions. The runs come from the certified `GoldilocksRegimesOccur`. In the
healthy one two users can be compared after the heal point, and in the one with an outage somebody can read before and
after it. That a transaction falls due within our longer latency is not shown.

## Our numbers

All are in message delays. `X` is the longest gap in slots between the leaders that `LedOn` asks for, and `k` the number
of results that lock.

| Number | Certified | Here |
| --- | --- | --- |
| latency, available and stable | `4 X + 6` | **`4 X + 9`** |
| latency, final (`m` is `finalSlots`) | `4 (X + 3 m) + 1` | **`4 (X + 3 m) + 4`** |
| longest outage | `4 k - 5` | same |
| recovery after an outage | 9 | same |
| arming lag before an outage | `4 k + 6` | same |
| look-back of an outage | `8 k + 6` | same |
| catch-up | certified number `C` | same; the proofs hold for every `C` from 12 to 19 |
| heal point | from `goldilocksAdvert` | same |

The 3 delays of latency come from the proof: it starts with the first slot that begins after the transaction was
submitted. For the final ledger 1 delay more than today would do (`Combined/TodayFinality`). It has 3 so that one advert
serves all ledgers.

## What the proof never uses

This is about `Sleepy` and `Outage`. `Healthy` has not been gone through in this way.

**Read off the finished proof:**

- **The population condition counts only at the end of the run.** There it gives that more than a third of the
  validators are honest, which finality needs. At all other times, only the condition on committees is used.
- **Its look-ahead is not used.**
- **Of the committees during an outage, only the one of the current slot counts** (`World.outnumbered` with `δ = 0`).
  The condition is also there for all committees within the look-back.
- **No bound on offenders is needed**, for safety, for progress, or after an outage. Only that there is always a head
  needs one, and the certified guarantees do not speak of that.
- **Transactions need to arrive on time only for liveness**, not for safety or for `persists`.
- **Nothing about slow messages** is used. These two regimes do not promise it either.

**Arithmetic by hand, not proved.** These numbers could be smaller for this proof:

| Number | Certified | This proof needs |
| --- | --- | --- |
| look-back of an outage | `8 k + 6` | about `8 k + 3` |
| arming lag | `4 k + 6` | `4 k + 4` |
| look-ahead for committees | 5 | 4 |
| catch-up | `C` | 11 for readers, 6 for members, 4 for leaders |

The outage length `4 k - 5` and the recovery time 9 have no slack in this proof.

This section is about the proof with optimistic confirmation off. With it on, the proof also uses the condition on
committees at the last moment of the run (`few_reached`), and it was not gone through for the numbers.

That this proof does not use a premise does not show that the certified theorem holds without it. The final ledger grows
only in a healthy run, and that proof does use the slow messages.

## Where the level asks for more than the regimes

**The others must be few in every slot**, for the output to survive an outage (`Today.FewOthers`). The regimes give this
only up to the end of the run. So the proof cuts the run off after its last slot (`Check/TodayCallsOutage`), where no
more blocks arrive. With optimistic confirmation on it leaves out the others whose vote reaches nobody
(`Check/NodesTrim`, `few_reached`). By an argument on paper, few others during the outage are enough. To state it so, the level needs a
new rule for runs: that voters and others are disjoint members of the committee.
