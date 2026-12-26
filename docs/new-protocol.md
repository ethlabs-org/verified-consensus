# Add a protocol or a variant

How to add a variant of Goldilocks or ePBS, or a new protocol. [`layout.md`](layout.md) explains the folders. To
change a rule for everyone, read [Change a protocol rule](change-a-rule.md) instead.

Everything up to the last section is about a fixed validator set.

**What it costs.** Writing down a new protocol is cheap: the rules and statements of ePBS are 7 files. Proving it
correct is not: the ePBS proofs are about 600 files, although ePBS reuses the finality gadget, the frame and the node
of Goldilocks. So choose the route that shares the most with what is already proved.

## Choose a route

| What you want | Route | Example |
|---|---|---|
| The same protocol with one more choice | 1. A parameter | `optimistic` and `deepDepth` in Goldilocks |
| Another available chain on the same finality gadget | 2. A new instance on the shared node | ePBS |
| A slot-based protocol of another kind | 3. A new chain shape | None is proved. Goldilocks uses this route inside its proofs. |
| Another way to change the validator set | [The last section](#another-way-to-change-the-validator-set) | Dynasties |

### Route 1: a parameter

Add a field with a default to `Setup` or `ACParams` for Goldilocks, or to `EpbsParams` for ePBS, and use it in the
rule. Then follow [Change a protocol rule](change-a-rule.md). No folder, layer or statement is new.

A certified statement covers every value of a field, unless it says otherwise. So either prove the new values correct,
or restrict the statement to the default. The quorum rule, for example, is a field that the certified statements fix
to the stock two-thirds rule. A restriction changes a certified statement and needs its own review.

### Route 2: another available chain on the shared node

1. Define the state and the handlers of your chain, and put them together as a `NodeAC`: an `ACInterface`
   (`Instances/Goldilocks/Spec/AC/Interface.lean`) at the payload of the shared node. ePBS does this in `epbsAC`
   (`Instances/EpbsGoldilocks/Spec/AC.lean`), over the parameters `ACParams` that both protocols share.
2. State the protocol directly as a `ProtocolFamily`: who signs in which role, what a message is, and what runs at a
   tick, at a delivery and after a restart. Copy the structure of `Instances/EpbsGoldilocks/Spec/Family.lean`. You
   need no chain shape.
3. Reuse what holds for any available chain. `ProtocolBlocks` has the finality gadget, the frame and the node. What it
   asks of your chain is `ACInterface.Requirements` (`Instances/Goldilocks/Milestones/Spec/AC/Interface.lean`): for
   example, that heads extend the finalized block. `Instances/EpbsGoldilocks/Proofs/Compose` shows how to meet it.
   `Instances/Goldilocks/Lemmas/Generic` has results about healing and sleepy participation for any available chain
   that meets the contracts in `Milestones/Statements/Generic`. Goldilocks proves these contracts and is their only
   user today; ePBS meets none of them. So treat them as a start and not as a finished route: your chain would have
   to prove the contracts itself.
4. Prove the rest for your chain: votes, locks, confirmation, message delivery, and each regime. **This is most of the
   work, and nothing shared does it for you today.** The Goldilocks proofs about its available chain are about its own
   rules, and ePBS proves its own from the start.

### Route 3: a chain shape

A `ChainShape` (`Milestones/Shape/Shape.lean`) describes a protocol by its slots, duties, committees and one state machine.
If it meets `ShapeObligations` (`Milestones/Shape/Obligations.lean`), `ShapeObligations.correct` in
`ConsensusLean/Main.lean` gives the system-level `CorrectProtocol`. This saves the generic part of the proof: runs,
logs, and the step from claims about chains to claims about ledgers. Proving the obligations is still the main work.

A chain shape is a tool for the proof, not part of the claim. State the protocol directly as a `ProtocolFamily` as well,
state correctness about that, and prove that the compiled shape is the same protocol, as Goldilocks does
(`Instances/Goldilocks/Family.lean`, `Instances/Goldilocks/Milestones/AsChainShape.lean` and
`Instances/Goldilocks/Lemmas/Obligations/Family.lean`). The shape and its obligations go to `Instances/<P>/Milestones`.

`ConsensusLeanTest/Shape/{Bft,Tendermint}.lean` show how to write the timing contract of another protocol. They are examples of
the numbers only; no protocol is defined or proved there.

## State what is correct

Write the statement before the proofs, in `Instances/<P>/Statements/`, at full strength
([`CONTRIBUTING.md`](../CONTRIBUTING.md#statements)). Use the generic definitions, not a copy of them:

- `Leaders` (`Spec/Model/Leaders.lean`): the slot grid, who proposes in each slot, and the committee that the
  assumptions are about.
- `Advert` (`Spec/Correct.lean`): the protocol's numbers, such as its latency and healing time, and its leader
  patterns.
- `AlwaysCorrect`, `SleepyCorrect` and `HealthyCorrect` (`Spec/Correct.lean`), which say what is guaranteed for a
  protocol, its leaders and its advert.
- `Occurs` (`Spec/Occurs.lean`), which says that the assumptions can really be met.

`EpbsCorrect` and `EpbsRegimesOccur` (`Instances/EpbsGoldilocks/Statements/Correct.lean`) are the shortest example.

**A finished proof does not make a statement certified.** Certified means that it is in `Challenge.lean`. Until that
is decided, prove it, pin its type and axioms in `ConsensusLeanTest/MilestoneAxioms.lean`, and write "proved, not
certified" wherever you mention it. Do not add its module to `milestone_statements_modules` in
`scripts/boundaries.toml`: every closed statement of a module in that list must be in `Challenge.lean`.

## If you change what a protocol can promise

The layered model (`ConsensusLeanTest/Layers`, [`layers/DESIGN.md`](../layers/DESIGN.md)) has a generic layer that says what any
protocol can promise: `Generic/Problem` and `Generic/Correct`. Three protocols of different kinds use it: Goldilocks,
Simplex, which has rounds and no slots, and a longest-chain protocol, which has no votes. `Layers/Members` states what each
of them promises.

**A change of the generic layer has to work for all three.** Simplex and the longest chain are there for this: they show
that nothing in the layer is made for Goldilocks. If one of the three no longer builds, change the generic layer again. Do
not weaken the claim of that protocol, do not give it a copy of a generic definition, and do not make an exception for it.

A new protocol at paper level gets a folder of its own under `ConsensusLeanTest/Layers`, with the protocol and its claim in
`Level` and the proof in `Proof`, and a theorem in `Members`. Give it an entry under `[[independence]]`, like that of Simplex,
and add its `Level`, with the files that it imports, to
`trusted_paths` and `readback_paths`.

## Register the new folders

`scripts/check-boundaries.py` names most of what is missing. In `scripts/boundaries.toml`:

- One `[[layer]]` each for `Spec`, `Statements`, `Lemmas` and every `Proofs/<M>`, and one for `Milestones` if you have
  statements that only the proofs use. `Spec` and `Statements` are `protected = true` and `expose = true` and carry a
  `surface` name. `allow` lists only the layers directly below.
- Your topmost layers in the `allow` list of the layer `Test`: `Statements` at first, later the `Proofs` layers above
  it. Without this no test may import them, and `MilestoneAxioms` cannot pin your theorem.
- Under `[checks]`: the surface name in `protected_surfaces`, the rule and statement folders in `trusted_paths` and
  `readback_paths`, the proofs folder in `proofs_component_prefixes`, and the mapping page in `doc_name_files`.
- The proofs folder in `milestone_parents`, at the top of the file, once its first layer exists. An entry that matches
  no layer fails.
- An `[[exception]]` with a reason if you need a lemma file of another protocol. Prefer to move the lemma to
  `ProtocolBlocks`.

Nothing is needed under `[[independence]]` for an instance: a new folder of the library counts as fixed-set code by default.

And outside it:

- `scripts/mk-roots.sh`, then `RUN_DIR="$(mktemp -d)" scripts/check.sh --update-snapshot`, which writes the snapshot
  of the new surface and then fails on purpose. Review the snapshot like code.
- The protocol text in `specs/<protocol>/tex/` and a mapping page `docs/<protocol>-mapping.md`, both in lower case as
  for `epbs-goldilocks`. Every declaration that the page names goes into `ConsensusLeanTest/Index.lean`.
- [`TRUST.md`](../TRUST.md): the protected layers, and the list of surfaces, which [`checks.md`](checks.md) repeats.
- [`definition.md`](definition.md): the reading order of the new files, and the numbers of your protocol. If your
  statement is certified, the README's table too.
- Tests in `ConsensusLeanTest/<P>/`: the witnesses and the finite model that
  [`CONTRIBUTING.md`](../CONTRIBUTING.md#statements) asks for, one concrete run that finalizes a block, and one test
  for every rule that rejects something.

Then run the checks as in [step 6 of the other guide](change-a-rule.md#6-update-the-records-and-run-the-checks).

## Another way to change the validator set

A *policy* decides when the deposits and exits on the chain start to count for finality. Two are proved correct for
Goldilocks and ePBS: dynasties, which are certified, and the joint handover, which is not. This section is for whoever
adds a third. Available-chain votes and committees are the same under every policy.

### What to define

A policy is a `Mechanism` (`Goldilocks/TableRule/Spec.lean`): a small state kept along each chain, a start, a step after
every block, and the list `applied`. Each number `k` in `applied` stands for one *table*: the genesis set with the first
`k` requests of the chain applied. A block's signers are a quorum if they hold two thirds of the weight in **every**
table. So a policy chooses how many tables test the next block and how far each has read, and nothing else.

A protocol with another finality gadget cannot use this. It defines its own `SetView` (`Spec/Dynamic/Correct.lean`) and
proves the guarantees for it.

### What to prove

Two facts, both in `Lemmas/TableRule/Policy.lean` and both about chains alone. No protocol, run or network occurs in them.

- **`HandsOver`: conflicting chains still share a table.** It has three parts. The policy takes no request back. Its
  tables change only at a block that advances the height. And two chains that have both reached height `j`, agree on every
  height below it and have finalized nothing from there on have one table in common from height `j - 1` on, whose table
  tests the block that comes next. Accountability and the bound on faults rest on this.
- **`Settles r`: `r` rounds apply a request.** A round ends when the height advances and the chain has finalized a block
  proposed after the round before ended. After `r` of them every table applies all requests that were on the chain at the
  start.

`Marked.handsOver` does most of the first proof if the state changes only when the height advances and remembers the slot
of its last change, if `applied` never exceeds the requests on the chain (`Counts`), and if the policy takes nothing back
(`Forward`). What is left is one question: once a change rests on a finalized block, which table is still used on every
chain that contains that block and has not changed more often since?

Then `goldilocks_with` and `epbs_with` (`Proofs/TableRule/Main.lean`) give `GoldilocksWith` and `EpbsWith`: the certified
texts with your policy in the place of dynasties. **On a healthy run with enough honest leaders, a finalized request takes
effect within `r` rounds**, each of four final latencies and four delays, and one catch-up. The time counts from its
finalization or from the heal point, whichever is later. The code also calls a round a handoff.

### An example: the joint handover

One table tests a block. When requests wait, a handover starts: the old table and a new one with all requests so far both
have to pass. It ends when the chain has finalized a block of the handover, and then only the new table is left.

- *Why chains share a table.* Whoever ended the handover did so on a finalized block. The other chain contains that block
  too, so it has the new table as well.
- *Why `r` is 3.* A request can arrive just after a handover started. One round ends that handover, one starts the next,
  and one ends it.

It took six files: `Milestones/JointRule/{Spec,Headline}`, `Lemmas/JointRule/Handover` (255 lines, where all the work is)
and `Proofs/JointRule/Main` for Goldilocks, and a headline and a proof of a few lines for ePBS. No existing proof changed.

Put yours in the same places. Keep the definition under `Milestones` until its headline is to be certified, and leave
`TableRule` as it is, because both certified headlines use it. Register the folders as above, and **add each one to
`exclude` of the entry `static` under `[[independence]]`**; until then the check fails, because fixed-set code must not
depend on these folders. [`layout.md`](layout.md#changing-validator-sets) lists them.

### What does not fit

| Policy | What fails |
|---|---|
| One table, replaced at once | `HandsOver`: two conflicting chains can have no table in common |
| Tables that change at fixed heights, finalized or not | `HandsOver`, for the same reason |
| A queue with a limited rate | `Settles`: how long a request waits depends on how many are before it. The certified definition asks for one deadline for all |
| Another threshold than two thirds, a request applied in parts, or another order | It cannot be written as a `Mechanism` |

### What is not promised, whatever the policy

- **A participant who was not there at genesis.** The keys are fixed and each has weight one at genesis. A validator can
  exit and come back (`ConsensusLeanTest/Valset/Joins.lean`), but no new key can appear.
- **That a request is genuine.** Nothing checks who sent it or that a deposit is paid: a forged exit is a request. In
  ePBS, a request that only a payload carries does not count.
- **A limit on how much changes at once.** One step can replace most of the weight.
- **Rest for those who left.** The regimes still count every validator in the available chain and in committees, so an
  honest one must stay awake after its exit.
- **That an exit ends all responsibility.** When a node that is behind accepts a block of an old fork, the old sets are
  charged with the validators that are faulty now, exited ones included.
- **Anything once everybody has left.** Then no set has weight, and the healthy guarantees claim nothing.
