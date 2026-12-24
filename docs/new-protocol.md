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

`ConsensusLean/Examples/Shape/` shows how to write the timing contract of three other protocols. They are examples of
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

Nothing is needed under `[[independence]]`: a new folder counts as fixed-set code by default.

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

The folders for a changing validator set are listed in [`layout.md`](layout.md#changing-validator-sets).

What it means to be correct is stated once, in `Spec/Dynamic/Correct.lean`, for any protocol that can show the
validator sets it counts with, as a `SetView`. The header of that file lists what a reader must check of it, and the ways
of changing the set that do not fit.

If your protocol holds a Goldilocks node, you get its `SetView` from `views` (`TableRule/View.lean`), for any
`Mechanism` (`TableRule/Spec.lean`), which is a way of changing the set. Dynasties are one, in `DynastyRule/Spec.lean`.
A protocol with another finality gadget defines a `SetView` of its own.

For another mechanism, a *policy*:

1. Define it in an unprotected folder, `Instances/Goldilocks/Milestones/<Name>Rule/`, until its headline is to be
   certified. Do not change the definitions in `TableRule` for its sake: both certified headlines use them.
   `ConsensusLeanTest/Valset/Mechanisms.lean` has small examples of other mechanisms.
2. Prove two facts about it, both about chains alone (`Lemmas/TableRule/Policy.lean`). No protocol, run or network occurs
   in them.
   - `HandsOver`: it takes nothing back, its tables change only with the height, and two chains that agree below a height
     share a table there. This gives accountability and the bound on faults. `Marked.handsOver` reduces the last part to
     one question if the state changes only with the height and remembers the slot of its last change: which table is
     still in use on every chain that extends the block on which the last change rests?
   - `Settles r`: after `r` rounds of fresh finality every table applies a request.
3. State the headlines as `GoldilocksWith` and `EpbsWith` (`Milestones/TableRule/`), which are the certified texts with a
   policy in the place of dynasties, and prove them by `goldilocks_with` and `epbs_with` (`Proofs/TableRule/Main.lean`).
   The deadline is `r` handoffs, each of four final latencies and four delays, and the catch-up. No other file about Goldilocks or ePBS changes.
4. Register the folders as above. **Add each new folder to `exclude` of the entry `static` under `[[independence]]`**;
   until then the check fails, because every other folder must stay independent of changing validator sets.

**What does not fit.** A policy that can leave a conflict without a common table is not accountable in this form; for
example one that changes a single table at once, or that changes tables at fixed heights whether or not the chain
finalizes. A policy whose deadline depends on how many requests wait, such as a queue with a limited rate, has no
`Settles r`, and the certified definition has no place for it either. A `Mechanism` only chooses how many requests, in
chain order, each table applies. So a policy with another threshold than two thirds, one that applies part of a request,
or one that changes the order cannot be written as one.

The joint handover is an example. Normally one table tests a block, and while a change is under way the old and the new one
do. It needed four files for Goldilocks (`JointRule` in `Milestones`, `Lemmas` and `Proofs`) and two for ePBS.

A larger change to Goldilocks itself also reaches these proofs, since they use the fixed-set ones, and can touch
hundreds of files in total.
