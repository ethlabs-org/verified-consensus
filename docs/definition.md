# The definition of a correct consensus protocol

This page says in prose what the certified statements mean: what they claim, which files to read, the guarantees, the
assumptions and their numbers, what the execution model fixes, and what is out of scope. The README has the summary, and
[`TRUST.md`](../TRUST.md) says what you must trust. Paths are under `ConsensusLean/` unless they start with it or name a
page.

The definition has two layers. **The problem** (`Spec/Problem/`) says what users read, who is awake and who is faulty,
when a message must have arrived, and what safety and liveness mean. **The execution model** (`Spec/Model/`) runs a
protocol's code, event by event, for validators with keys and signatures. `Spec/Correct.lean` states on single runs of
the model what a correct protocol guarantees. Comments call these layers L0 and L1.

## The certified statements

`Challenge.lean` certifies seven:

- `GoldilocksCorrect` and `EpbsCorrect` (`Instances/<P>/Statements/Correct.lean`): the protocol is correct, with a fixed
  validator set and the stock quorum rule, `⌈2n/3⌉` signers.
- `GoldilocksRegimesOccur` and `EpbsRegimesOccur` (same files): the assumptions of those two can be met. The Goldilocks one
  gives sleepy runs and outages for every setup, and healthy runs too for the setups that have an assumption set `A`
  (below), at the leader windows that `A` admits.
- `CutShort` (`Spec/Correct.lean`), for every protocol: a run cut short at time `b` is a run, and at the end of every time
  up to `b` every node reads the same in it.
- `GoldilocksDynamicCorrect` (`Instances/Goldilocks/DynastyRule/Dynamic.lean`) and `EpbsDynamicCorrect`
  (`Instances/EpbsGoldilocks/DynastyCorrect.lean`): the protocol is correct while its validator set changes.

This is the Goldilocks headline without its docstring:

```lean
def GoldilocksCorrect : Prop :=
  (∀ c, (schema.output c).isSome) ∧
  ∀ S : Setup, (∀ gp, S.quorum gp = .stock gp.n gp.hn) →
    AlwaysCorrect (goldilocksFamily S) (goldilocksTxs S) (1 / 3) ∧
    SleepyCorrect (goldilocksLeaders S) (goldilocksSleepyAdvert S) ∧
    ∀ A : ContractAssumptions S,
      (goldilocksAdvert A).params.OptimalFaultTolerance ∧
      HealthyCorrect (goldilocksLeaders S) (goldilocksAdvert A)
```

It says that Goldilocks provides all three ledgers and is correct at every setup `S` with the stock rule. `S` holds the
protocol's parameters, among them the voting committee: everybody, or one per slot. `goldilocksFamily S` is the node as a
protocol of the model, `goldilocksLeaders S` names its slots and proposers, and `goldilocksAdvert A` holds its
numbers ([below](#the-numbers-of-the-two-protocols)). `A` collects the timing assumptions. The sleepy guarantees need
none: their numbers, `goldilocksSleepyAdvert S`, are the same ones and depend on `S` alone. `EpbsCorrect` has the same
form over one parameter set `ep`. Its only timing assumption, `3·fgSlots ≤ timeout`, is likewise asked only for
the healthy guarantees.

## Reading order: the trusted files

These files say what the guarantees mean, for any protocol. Read them in this order. The generated library root only
collects imports.

<!-- spec-files -->

1. `ConsensusLean/Init.lean`: the shared Mathlib imports; no declarations.
2. `ConsensusLean/Spec/Problem/Basic.lean`: time, transactions, ledgers, the three services (final, stable, available), who is awake, faulty and ready, traces and communication logs.
3. `ConsensusLean/Spec/Problem/Network.lean`: when a sent message must have arrived: partial synchrony, synchrony up to a time, an outage, slow messages.
4. `ConsensusLean/Spec/Problem/Properties.lean`: agreement, no rollback, nesting, liveness, protection through an outage, and accountability.
5. `ConsensusLean/Spec/Problem/Regimes.lean`: the numbers a protocol advertises (`Params`), and the participation and fault bounds.
6. `ConsensusLean/Spec/Problem/Activity.lean`: when a sample run really tests a claim.
7. `ConsensusLean/Spec/Model/Objects.lean`: a message: who signed it and in which role, what it says, and what it carries.
8. `ConsensusLean/Spec/Model/Protocol.lean`: what a protocol supplies: roles, selections, the committee that the assumptions are about, duties, handlers, outputs and the slashing rule.
9. `ConsensusLean/Spec/Model/Run.lean`: a run, and the engine that runs the protocol on it.
10. `ConsensusLean/Spec/Model/Conditions.lean`: the rules every run follows (`StructuralValid`), and what a forged signature is.
11. `ConsensusLean/Spec/Model/Evidence.lean`: when a validator is slashable, and what a hash collision is.
12. `ConsensusLean/Spec/Blocks/TimeGrid.lean`: slots of a fixed length.
13. `ConsensusLean/Spec/Blocks/Progress.lean`: honest leaders at a pattern of slots that keeps recurring.
14. `ConsensusLean/Spec/Model/Leaders.lean`: which role leads each slot.
15. `ConsensusLean/Spec/Correct.lean`: **the guarantees**, the regimes they assume, and `CutShort`.
16. `ConsensusLean/Spec/Occurs.lean`: that the regimes can be met, on runs where something is at stake.
17. `ConsensusLean/ProtocolBlocks/Spec/Blocks.lean`: the block format of slot-based protocols, and how a chain is read as a ledger.
18. `ConsensusLean/ProtocolBlocks/Spec/Roles.lean`: proposer, committee and poll roles.

<!-- /spec-files -->

Then read the protocol you care about, in the folder `Instances/Goldilocks` or `Instances/EpbsGoldilocks`:

1. **Goldilocks:** `Spec/Common`, `Spec/FG` (finality gadget), `Spec/Frame.lean` (the block tree it hands to the available
   chain), `Spec/AC` (available chain), `Spec/Node`, `Spec/Run`; then `Spec/Engine/{VoteBinding,Wire,Adapter,Node}.lean`
   for who signs votes, the messages, and the steps that the engine runs; `Family.lean`, the protocol that the headline
   is about; and `Statements/Correct.lean`.
2. **ePBS Goldilocks:** it reuses the finality gadget, the frame and the node of step 1. Its own available chain is
   `Spec/{Ballots,ForkChoice,Confirmation,RefinedPath,AC,Family}.lean`; then `Statements/Correct.lean`.
3. **A changing validator set**, only if you need it: `ConsensusLean/Spec/Dynamic/{Set,Correct}.lean`;
   `TableRule/{Spec,Node,View,Host}.lean` and `DynastyRule/{Spec,Dynamic}.lean` of Goldilocks; and for ePBS
   `TableHost.lean` and `DynastyCorrect.lean`. No file of a fixed set imports these.

## What a correct protocol guarantees

A protocol serves up to three ledgers. **Final** is safe under any network. **Available** stays live when many validators
sleep. **Stable** also survives a bounded outage. Two of them may be one output: in both protocols, available and stable
are the same confirmed ledger. The guarantees come in three groups, by what they assume. Each holds for every finite set
of validators, every environment and every run that follows the rules of a run.

| Group | Guarantee | Assumes | In words |
|---|---|---|---|
| `AlwaysCorrect` | `nested` | nothing | final is a prefix of stable, and stable of available, in every honest read |
| | `finalMonotone` | nothing | the final ledger of an honest node never rolls back |
| | `noRepeats` | nothing | no honest read lists a transaction twice |
| | `noneInvented` | no forgery or collision | what an honest node reads was submitted or relayed to some node, or is in an object that the reader has seen and a faulty validator signed |
| | `finalAccountable` | no collision | two conflicting final reads convict a fraction `α` of the validators, from what the two readers saw |
| | `nonFraming` | the validator's own signature was not forged | a validator honest at `d` is not convicted by what nodes saw while honest up to `d` |
| `SleepyCorrect` | `sleepySafe` | `Sleepy` | ready readers of available and stable agree, and their reads only grow |
| | `sleepyLive` | `Sleepy`, leaders | a transaction reaches available and stable within the latency |
| | `persists` | `Outage` | what a ready node read as stable at `T`, before the outage, is a prefix of every ready read of available from the recovery point on |
| `HealthyCorrect` | `healthyLive` | `Healthy`, leaders | from the heal point on, a transaction reaches every ledger within its latency |
| | `healedSafe` | `Healthy`, leaders until the heal point | from the heal point on, ready readers of available and stable are safe, whatever happened before |

All sleepy and healthy guarantees also assume that no signature is forged and no collision is seen in the run. The rest of
this section says what the words mean.

- **Ready** at `t`: honest, and awake throughout the catch-up before `t` (`EnvPoint.Ready`). A node that slept for long
  may still hold an old fork, so only ready readers are promised the available and stable ledgers.
- **Live** (`TxLive`): a transaction submitted by `t` to an honest awake node is in the read of every ready node from
  `max t start + ΔAC + latency` on, where `start` is 0 or the heal point.
- **Leaders** (`LedOn`): the leader pattern recurs. Every window of `X` slots contains a slot from which the whole pattern
  is led by honest ready proposers, who stay honest for one more delay so that they cannot contradict their own proposal.
  Only windows that fit in the period and in the run, with the whole pattern, count.
- **Forgery** (`Run.Forgery`): a node accepted a signature of a validator honest at that time, who had not released that
  very object. **Collision** (`Run.HashCollision`): two different items that nodes saw while honest have one hash. If one
  happens late in a run, `CutShort` lets you apply the guarantees to the part before it, wherever their assumptions hold
  in that part.
- **`txs`**, an argument of `AlwaysCorrect`, lists the transactions that an object contains or commits to. A reader has to
  check it for each protocol (`goldilocksTxs`, `epbsTxs`), because a list with too much weakens `noneInvented`.

**The assumptions can be met.** `Occurs` asks for a run without a forgery or a collision in each regime (`SleepyOccurs`,
its part without the healthy regime, only in the sleepy and outage regimes), at every `ΔAC > 1`: once with the same
validators faulty throughout, and once with a validator that is compromised while its transaction or read still matters.
A transaction must be owed to somebody who never received it directly, or a stable read must be protected. The sleepy
regime must also occur with very few honest validators awake. In the outage runs an honest validator must be asleep, a
message between two honest validators must arrive only after the outage, and the protected stable read must contain a
transaction that was submitted to an honest, awake validator. The message is late and not lost for good: after an outage
the network owes ordinary messages again. `Params.Room` says how many validators this takes: five, at the fractions of
both protocols.

## The regimes

`c` is the catch-up. All times are cut off at the horizon, the end of the run.

| Regime | Network | Validators | Every nonempty selected committee |
|---|---|---|---|
| `Sleepy` | synchronous throughout | at every `t`, those ready at `t` and still honest `ahead` delays later make up more than a fraction `θ` of themselves and those faulty by then | the same inside the committee, with look-ahead `committeeAhead` |
| `Outage T b₀ b₁` | every deadline up to `b₀` is kept, and the network is synchronous again from `b₁`; `T + lag·ΔAC ≤ b₀` and `b₁ ≤ b₀ + budget·ΔAC` | as in `Sleepy`, but whoever was awake in the last `η` delays and is not ready counts against the threshold, and the catch-up is `max c (η·ΔAC − 1)`. Readers keep `c` | the same inside every committee selected in the last `η` delays |
| `Healthy g` | synchronous from `g`; slow messages within `slowDelay` delays of `g` and of their sending | fewer than `β·n` faulty by the horizon, and every honest one awake from `g` on | fewer than `βK` of it faulty by the horizon, if selected from `g` on |

Three points are easy to miss.

- **Faults are counted later than participation.** A signature made at `t` can be used some delays later. If its signer
  were compromised in between, it could count twice, as support and as a fault. So the bounds take the faults of the later
  time and drop those validators from the support (`EnvPoint.retain`).
- **An outage does not ask that anybody in particular stays awake.** Validators may fall asleep during it.
- **Healthy means that every honest validator is awake**, not only two thirds. Liveness with sleeping validators is the
  subject of the sleepy regime.

### Recovery after asynchrony

**One guarantee covers recovery after any period of asynchrony**, however long it lasted: `healedSafe`. It assumes the
healthy regime from some time `g` on. The network is synchronous again and slow messages arrive in time. Fewer than `β·n`
validators and fewer than `βK` of each committee are faulty, and all others are awake. A validator that stays offline can
be counted as faulty. The leader pattern must recur until the heal point, which is `heal` delays after `max g 0`: in both
protocols `24k + 20·timeout + 36X` delays, plus `68 + 5G` in Goldilocks and `76` in ePBS. In ePBS the timeout must be at least
`3·fgSlots`, in Goldilocks at least 6 and `2·finalSlots` ([the numbers](#the-numbers-of-the-two-protocols)).

From the heal point on, ready readers of available and stable are safe, whatever happened before. This says nothing about
earlier reads: a block confirmed before the heal point may still be rolled back, unless it is final or `persists` protects
it. If the leaders keep recurring, `healthyLive` adds liveness from the same point. In ePBS that also needs good slots
to recur ([below](#good-slots-what-epbs-assumes-about-builders)); `healedSafe` does not.

An outage is only one way to get there: after it, the network is synchronous from `g = b₁`, and the healthy guarantees
apply if their other assumptions hold. **Only `persists` is specific to outages.** It protects what a ready node read as
stable at least `lag` delays before the outage, from `recovery` delays after its end. It assumes the `Outage` regime, not
the healthy one.

**If too few validators return, recovery is not guaranteed.** With a third or more of all validators faulty or offline,
or half or more of a committee, no certified guarantee says that new confirmations are safe after asynchrony: they may be
rolled back. If enough validators return later, `g` is the time from which every honest validator is awake and the
network is on time. The final ledger never rolls back, and `persists` keeps its own terms. A related open point is O.1 in the
[claims paper](../specs/goldilocks/tex/goldilocks-claims.tex) ("O.1: recovery after GST"): how soon finality gets past
what an asynchronous period left behind. It assumes the healthy regime, so it does not cover this case either.

### The network rule

An ordinary message that an honest node sends at `t` is held, strictly before `max t g + ΔAC`, by every honest node that
is awake from `t` until then. A node that wakes at `u > t` and stays awake holds it strictly before `max u g + ΔAC`: a
restart loses what was received before, and the network serves it again. Transactions submitted to an honest awake node
follow the same rule. This is `CommLog.PSync g`. Synchrony is `g = 0`, and the outage network joins synchrony up to `b₀`
with `PSync b₁`.

- **Slow messages.** A protocol may mark some messages as slow (`Protocol.slow`). The network owes them only in the
  healthy regime, within `slowDelay·ΔAC`. In both protocols these are finality votes sent on their own, and relays that
  carry nothing else. A vote inside a block arrives with the block.
- **A send stays owed** after its sender is compromised, and a submission after its recipient is.
- **Messages of faulty validators** are owed to nobody until an honest node forwards them, for forwarding is an honest
  send. How many equivocations nodes forward is up to the protocol.
- **Attachments** arrive with the message that carries them, with no limit on their number or size.
- **At `ΔAC = 1`** delivery is within the same time unit. The guarantees cover that case; the sample runs start at 2.

### Committees (`participationRole`) and signing roles (`act`)

A protocol may count participation inside a committee as well as among all validators. `Protocol.participationRole`
names the role whose holders the regimes watch at each time. It is part of the assumptions; the engine does not read it.
In Goldilocks it is the voting committee of the slot, if the setup has one. In ePBS it is the committee that votes for
heads.

**The committee is an assumption, and the protocol names it.** Every regime bounds the faults in every nonempty committee
it covers, and none asks for more than one member. A one-member committee selected after the GST is therefore a trusted
party, which the fractions `θ`, `β` and `βK` do not show. The Goldilocks statements hold for every committee size, and the
ePBS ones for every `headSeats > 0`. So read the size next to the fractions. No regime bounds the faults in another
committee, such as the one that votes on ePBS payloads; for liveness, good slots do (below). That the
watched committee is the one whose votes count is for the reader of the protocol to check.

A duty returns each message with the role to sign it in (`act`). The engine signs it only if the key holds both the duty's
role and that one. Goldilocks uses this to sign a late vote in the role of the vote's own slot.

## The numbers of the two protocols

The assumptions depend on what a protocol chooses: its numbers (`Params`) and leader patterns, the watched committee
(`participationRole`), how each role is selected (`selSpec`), and which messages may be slow (`slow`). For Goldilocks,
`ContractAssumptions` adds bounds on the signing and release schedules. All durations are multiples of `ΔAC`. `k ≥ 2` is
the lock window in slots, `X` the leader window in slots, and `fgSlots ≥ 2` the delay of finality votes in slots. A slot
is 4 delays.

| Number | Goldilocks | ePBS Goldilocks | A larger number |
|---|---|---|---|
| fractions `θ`, `β`, `βK`, `α` | ½, ⅓, ½, ⅓ | the same | |
| `catchUp` | 12 | 12 | fewer readers and supporters are ready |
| `ahead`, `committeeAhead` | 5, 5 | 5, 5 | stronger assumption |
| `slowDelay` | `4·fgSlots − 6` | the same | weaker assumption |
| outage `lag` | `4k + 6` | the same | stronger assumption |
| outage `budget` | `4k − 5` | the same | longer outages are covered |
| outage look-back `η` | `8k + 6` | the same | stronger assumption |
| outage `recovery` | 9 | 9 | weaker guarantee |
| `heal`, all ledgers | `24k + 20δ_t + 36X + 68 + 5G` | `24k + 20·timeout + 36X + 76` | weaker guarantee |
| `latency`, available and stable | `4X + 6` | `4N + 12`, if every `N` slots have a good one | weaker guarantee |
| `latency`, final | `4(X + 3·finalSlots) + 1` | `4(N + X + 3·fgSlots) + 3`, likewise | weaker guarantee |
| leaders, available and stable | one proposer | the same | |
| leaders, final | four, `finalSlots` apart | four, `fgSlots` apart | |
| timeout | `δ_t ≥ 2·finalSlots` and `δ_t ≥ 6`, for the healthy guarantees | `timeout ≥ 3·fgSlots`, for the healthy guarantees | |

`G` and `R` bound how long a Goldilocks validator may wait for its turn to sign a finality vote, and then to release it.
Both are 0 by default. They enter `finalSlots = ⌈(4·fgSlots + R + G)/4⌉`, which is `fgSlots` by default. Goldilocks can
also use deep blocks as a source for finality votes (`deepDepth`, off by default). Their depth must then satisfy
`deep_final`, and it limits `X` (`DeepAdmits`). Like the timeout bound, these conditions concern only what is stated
under `A`: the healthy guarantees and the healthy runs that meet their assumptions. The sleepy guarantees hold at every
timeout, every depth and every `X`. The file `Instances/Goldilocks/Statements/Correct.lean` explains each
number, and [`decisions.md`](decisions.md#contract-numbers) gives the reasons.

`Params.OptimalFaultTolerance`, a part of both headlines, pins `θ`, `β` and `βK`. The definition itself admits other
fractions. The guarantees do not hide a bad number: a long healing time is still correct, so read the numbers too.

### Good slots: what ePBS assumes about builders

In ePBS transactions, and requests to join or leave, are only in payloads, which builders publish. So the liveness
clauses assume one thing more than the regimes: **good slots recur** (`GoodSlotsOn`), one in every window of `N` slots.
In a good slot (`GoodSlot`)

- the proposer is honest and ready;
- the builder is good: its payload has every transaction submitted more than three delays before the slot that the chain
  lacks. The builder may be faulty, somebody else, or the proposer itself;
- the payload is out in time: some node, honest at that moment, held it by one delay into the slot;
- of the payload committee seats that can vote, more than half are honest and ready.

All four have to come together in one slot. This is enough for liveness, not necessary.

**The assumption carries a lot: one faulty validator can be enough to stop all good slots.** An honest proposer takes the
first bid from outside that it holds for its slot. Bids cost nothing and may come early, so that validator can win every
slot and withhold every payload. The assumption is thus about the builders that get chosen. That a good builder exists
somewhere is not enough. The protocol has no rule for proposers against this.

An outside builder that follows the protocol can also be late. Unless it is eager, it waits for HEAD votes from three
fifths of the slot's whole HEAD committee before it publishes. With many asleep, or votes withheld or slow, it does not
publish in time, and the slot is not good.

The safety clauses stand next to the liveness clauses without this assumption
(`EpbsSleepyCorrect`, `EpbsHealthyCorrect`). With a changing validator set, a request counts from the first block that
builds on its payload, so nobody is promised to leave while good slots do not recur; once finalized, a request takes effect
whatever the builders do (`EpbsRequestsRun`).

## A changing validator set

`Spec/Dynamic/Correct.lean` states the same three groups with two changes.

- **Faults and convictions are weighed by stake.** A protocol shows the validator sets that decide each of its steps, for
  these protocols blocks, through a `SetView`. When an honest node is the first to accept a block, the validators faulty
  at that moment must hold less than `β` of the stake in every set that decides it. In the sleepy and outage regimes they
  only must not be able to decide it alone. A validator that left thus costs nothing once no honest node accepts new
  blocks under a set that contains it.
- **Requests take effect.** Deposits and exits are transactions of a fixed format. On a healthy run with enough honest
  leaders, every request that an honest awake node receives is finalized by a deadline, and every finalized request is
  applied by another: in both protocols, four final latencies and a catch-up later, counted from its
  finalization or from the heal point if that is later. In ePBS this final latency is `4(X + 3·fgSlots) + 1`, without the
  wait for a good slot.

Everything about the available chain still counts validators, and those that left as well. Every possible validator starts
with one unit of stake, so a deposit is a top-up or a return after an exit. Requests are not authenticated: a forged exit
is a request. The header of that file lists what a reader must check of a `SetView`, and further limits. Both protocols
change their sets by *dynasties* (`Instances/Goldilocks/DynastyRule/Spec.lean`).

## What the execution model fixes

A protocol is code: a state, roles, duties, handlers, outputs, and a slashing rule (`conflicts`). It cannot add an
assumption of its own, a condition on the network, or an excuse. The model supplies the rest, the same for every
protocol.

- **Time.** Every awake honest node ticks at every integer time. At one time, restarts come first, then ticks, then
  deliveries. What a delivery makes a node send leaves at that time. A tick reads what arrived earlier.
- **Keys.** One key per validator, known to all (`Run.key`).
- **Selection.** Who holds each role is fixed before the run, and may be the worst case that the protocol's rule admits:
  a fixed set, or any `m` keys (`SelSpec`). A node knows its own roles.
- **The selection check is exact.** A node discards an arriving object if any signature in it, at any depth, is by a key
  not selected for its role (`Run.accepts`). No statement covers a failure of this check.
- **Signatures** bind the key, the role, the content and the attachments in order.
- **Release.** The engine releases an honest node's message only if the node has seen everything the message carries, and
  drops it otherwise. It has no slashing protection, so never signing two conflicting messages is the protocol's task.
- **Arrival.** Every accepted object reaches the protocol's handler. Buffering and retries are the protocol's task. A
  restart keeps the protocol state that `restart` carries over, and the log of everything seen, which is evidence.
- **Hashes** are arbitrary data of the run, and only the engine evaluates them.
- **What honest code knows:** `n`, `ΔAC`, its own key and roles, and what it received. It never sees who is faulty or
  awake, the GST, or the hash function.

**The adversary** knows everything. Its set of faulty validators only grows (`EnvPoint.faultyAt`), and a compromise is
immediate and permanent. It then holds the ordinary key and can sign anything with it, also objects that claim an earlier
slot. A validator faulty at `t` is faulty for every event at `t`. What it sent or read while honest stays protected. The
statements cover every run that follows the rules, so every choice of schedule, delays within the network rule, selection
and compromise is covered. A constant set of faulty validators is a special case.

**What a reader checks of a protocol:** that its outputs are what users read, that `conflicts` is the slashing rule that is
enforced, that `txs` lists no more than an object contains, that the watched committee is the one whose votes count, and
that the numbers are acceptable. [`TRUST.md`](../TRUST.md#5-assumed-not-proved) lists what the model assumes about the
world.

## Scope

- **One GST and one outage per run.** After any asynchrony, a run counts as one whose GST is the end of the asynchrony,
  and `CutShort` covers the time before a later one. Runs with several outages, judged as a whole, are out of scope.
- **No recovery from compromise,** no delay before one takes effect, and no forward-secure keys.
- **Equal weights in the available chain.** Only finality votes can be weighed by stake.
- **`ΔAC` is known to the protocol,** and nothing is promised about being faster when the network is.
- **Bounded latency only.** Nothing is said about transaction validity, fees, capacity, message size or the share of
  honest blocks.
- **Worst-case leaders.** The statements know no public schedule: whoever leads, the pattern of honest ready leaders must
  recur. Probabilistic protocols, probabilistic adversaries and proof of work are not modelled.
- **Final must be accountable, and stable must be live when sleepy.** So a protocol whose stable ledger is its final one
  is correct only if that ledger grows while many validators sleep.
- **Readers are validators.** Clients that only read are not modelled.
- **During an outage only the always guarantees hold.** Nothing more is promised about available or stable reads until
  the recovery point.
- **A failure of cryptography counts for the whole run.** In a run with one forgery or collision anywhere, the sleepy and
  healthy guarantees claim nothing, also for the time before it, unless you cut the run short (`CutShort`).
- **Accountability compares two reads of one run,** and only of the final ledger.
- **The network does not spread proof of equivocation by itself.** If a faulty validator sends two conflicting messages,
  other nodes learn of both only through nodes that forward them.

## Beyond the certified definition

The proofs use an older, system-level definition, `CorrectProtocol`, and for Goldilocks also a generic form for slot-based
protocols, the chain shape. No certified statement reads either. If you read those proofs, start with
[The system-level definition](system-level-definition.md).
