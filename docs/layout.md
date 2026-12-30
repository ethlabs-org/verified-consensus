# Layout

What each part of the code is for, what may import what, and where a new file goes. The exact import rules are in
[`scripts/boundaries.toml`](../scripts/boundaries.toml), which `scripts/check-boundaries.py` checks in seconds without
a build.

- To change a rule of a protocol, read [Change a protocol rule](change-a-rule.md).
- To add a protocol or a variant, read [Add a protocol or a variant](new-protocol.md).

Everything up to the last section is about a fixed validator set. If that is all you need, stop before [Changing
validator sets](#changing-validator-sets).

## Read a claim before its proof

| Question | Start here (under `ConsensusLean/`) |
|---|---|
| What does a correct protocol guarantee? | `Spec/Correct.lean`, then `Spec/Occurs.lean`; in prose: [`definition.md`](definition.md) |
| What is an execution? | `Spec/Model/Run.lean`; `Spec/Model/Conditions.lean` for the rules a run follows |
| What is Goldilocks? | `Instances/Goldilocks/Family.lean`, then the rules in `Instances/Goldilocks/Spec/` |
| What is claimed about Goldilocks? | `Instances/Goldilocks/Statements/Correct.lean` |
| What is ePBS, and what is claimed about it? | `Instances/EpbsGoldilocks/Spec/Family.lean`, `Instances/EpbsGoldilocks/Statements/Correct.lean` |
| Where is that proved? | `Slots/Certified.lean` in `layers/ConsensusLeanLayers/`, for both protocols; the guarantees on every run in `Proofs/Always/Main.lean` of each instance's folder |

`Challenge.lean` lists what is certified, and [`definition.md`](definition.md#reading-order-the-trusted-files) gives the
full reading order of the trusted files. The library root `ConsensusLean.lean` is a generated list of every module, not a reading order.

## The layers

The table goes from what is read first to what builds on it, so a row mostly imports rows above it. `boundaries.toml`
decides: a few neighbouring rows interleave, for example the Goldilocks and the shared milestone statements.

| Folder under `ConsensusLean/` | What it is for |
|---|---|
| `Spec/{Problem,Model,Blocks}`, `Spec/{Correct,Occurs}.lean` | **Trusted.** What a run is, and what a correct protocol guarantees. Names no block format. |
| `ProtocolBlocks/Spec` | **Trusted.** The block format and signing roles that slot-based protocols share. |
| `Milestones` | Generic statements that no certified statement reads, with their vocabulary. Not trusted. `System.lean` has abstract systems of runs and their regimes, `CorrectProtocol.lean` the older definition of a correct protocol over them, `Shape/` the chain shapes, a generic way to describe a slot-based protocol, and `Review.lean` states that a chain shape meeting its obligations is correct in that sense. |
| `Lemmas`, `Proofs`, `Main.lean` | Proofs about any protocol or any chain shape. |
| `Instances/<P>/Spec`, `Instances/<P>/Statements`; for Goldilocks also `Family` | **Protected:** a reader of the claims relies on them. The rules of protocol `<P>`, and what is claimed about it. |
| `Instances/<P>/Milestones`, `Instances/Goldilocks/Results` | Statements used inside the proofs, and their vocabulary. Not trusted. |
| `ProtocolBlocks/{Lemmas,Milestones,Proofs}` | Proofs about the finality gadget, the frame and the node that Goldilocks and ePBS share. |
| `Instances/<P>/Lemmas` | The proofs about protocol `<P>`. |
| `Instances/<P>/Proofs/<M>/Main.lean` | One finished result each. Other layers import only its `Main`. |

`Init.lean` holds the shared Mathlib imports. The names `Core` and `ToMathlib` are reserved and hold no module yet.

Three rules explain most of the matrix:

- **Trusted and protected files never import a proof.** A reader can stop at the statements.
- **The rules of the finality gadget (`FG`) and of the available chain (`AC`) do not import each other.** They meet in
  the node: `Spec/Node` for the rules, `Lemmas/Compose` for the proofs.
- **No Goldilocks or shared module imports ePBS.** ePBS reuses Goldilocks rules, and proofs through `ProtocolBlocks`.
  With a fixed validator set, the two Goldilocks lemma files it uses directly are reviewed `[[exception]]` entries.

`allow` in `boundaries.toml` lists only the layers directly below; what those allow is allowed too. An `[[exception]]`
covers only the modules it names and must give a reason. Only layers with `expose = true` may use `@[expose]`: rules,
statements, milestone vocabulary, examples and tests, never lemmas or proofs. Lean exports the body of an `abbrev` and
of an instance of a non-`Prop` class anyway, and the checker does not flag those.

## Inside Goldilocks

`Spec/` has one folder per part of the protocol: `Common` (blocks, parameters), `FG` (finality gadget), `Frame.lean`
(the block tree that the finality gadget hands to the available chain), `AC` (available chain), `Node` (both
together), `Run` (a run of the node), and `Engine` (messages, signing roles, and the steps the execution model runs).
`Family.lean` states the protocol directly, and the headline is about that. `Milestones/AsChainShape.lean` states it again
as a chain shape. Some proofs and tests use that form.

The folders of `Lemmas/` build on each other in this order:

| Folder of `Instances/Goldilocks/Lemmas/` | What it proves |
|---|---|
| `Common`, `FGChain`, `FGStore`, `AC` | Facts about one part alone. Most lemmas about the finality gadget are in `ProtocolBlocks/Lemmas`. |
| `Compose` | The node: both parts together, over a run of the node |
| `Healing` | What holds some time after the network becomes synchronous |
| `Simulation` | Every engine run is a run of the node |
| `Obligations` | Coefficients and services that the proofs need |
| `Generic` | Results about healing and sleepy participation for any available chain on this node |
| `Growing/<subject>` | Runs in which the set of faulty validators grows. The certified statements use these. |

The folders outside `Growing` mostly take a fixed set of honest validators; those in `Growing` take a set that depends
on time. `Growing` repeats some subjects (`AC`, `Compose`, `Healing`, `Simulation`, `Obligations`), often by reusing
the fixed-set lemma, and has more of its own, such as `Sleepy` and `Outage`. So one rule usually has proofs in both.

ePBS has its own available chain in `Instances/EpbsGoldilocks/Spec` and reuses the finality gadget, the frame and the
node of Goldilocks. Its `Lemmas/` folders are named by subject in the same way.

## Inside the finality gadget's proofs

The proofs about the finality gadget that Goldilocks and ePBS share are in `ProtocolBlocks/Lemmas/FG`. Read its parts in
this order; each uses only the parts before it.

| Part | What it proves | Start with |
|---|---|---|
| `Chain` | One chain of blocks: what a block changes, which votes a chain rests on, accountable safety | `Transition`, then `Certificates` |
| `Store` | What one node holds: its blocks, their chain states, the stored justification, viable blocks | `Invariant`, then `Certificates` |
| `Run` | Several honest nodes over time: finalized safety, and finality in good windows | `FixedFaults`, then `Safety` and `Service` |
| `FinalWindow.lean` | The window of proposals that brings finality after healing | |

`Frame.lean`, next to `FG`, is about the block tree that the finality gadget hands to the available chain. `Frame`,
`ProtocolBlocks/Lemmas/AC` and the Goldilocks folder `Lemmas/AC` do not use `FG`. The ePBS folder `Lemmas/AC` and the
Goldilocks folder `Lemmas/Growing/AC` do.

## Inside the layered model

`layers/ConsensusLeanLayers/` has the arguments over many slots, on paper, and links them to the engine. Its folders, from the
simple to the detailed; [`DESIGN.md`](../layers/DESIGN.md) explains the design:

| Folder | What it has |
|---|---|
| `Generic`, `Members.lean` | What a correct protocol guarantees, without slots or votes. Goldilocks, Simplex and the longest chain meet it. |
| `Chain`, `Finality` | The laws that votes, results, locks, output and finality have to meet, and what follows from them |
| `Walk`, `GiveUp`, `FastLocks`, `ShortLocks`, `Optimistic`, `Weights`, `TwoProposers`, `ValidatorSet`, `Epbs` | One rule or feature each |
| `Paper`, `Plain`, `Framed`, `Combined` | Protocols on paper, put together from these. Today's are `Combined/Today.lean` and `Combined/TodayEpbs.lean`. |
| `Node`, `Restart` | Nodes that receive messages, sleep and restart |
| `Check` | The proofs of the claims, and example runs. `All.lean` lists the claims. |
| `Execution` | The execution model of the library in the words of `Generic` |
| `Slots` | A run of the engine is a run on paper, for both protocols, and the certified theorems (`Certified*.lean`) |
| `Simplex`, `LongestChain` | Two other protocols, on paper only |

## Where a new file goes

| New file | Place |
|---|---|
| A helper that one proof needs | In that proof's file. A new public lemma in a widely imported module rebuilds all its importers. |
| A lemma about any run or any chain shape | `Lemmas/{Problem,Model,Blocks,Shape}` |
| A lemma that both Goldilocks and ePBS need | `ProtocolBlocks/Lemmas/<part>`. For the finality gadget: `FG/Chain`, `FG/Store` or `FG/Run`, whichever comes first and has what the proof needs |
| A lemma about Goldilocks | `Instances/Goldilocks/Lemmas/<subject>`, or `Lemmas/Growing/<subject>` when the honest set depends on time |
| A lemma about ePBS | `Instances/EpbsGoldilocks/Lemmas/<subject>`; there is no `Growing` folder |
| A statement used inside the proofs | `Instances/<P>/Milestones/Statements` |
| The headline of a protocol | `Instances/<P>/Statements`. It is certified only once it is in `Challenge.lean` ([`decisions.md`](decisions.md#trusted-surface-and-challenge-scope)). |
| An argument over several slots, for Goldilocks, ePBS or both | `layers/ConsensusLeanLayers/`: on paper in the folder of its rule, its link to the engine in `Slots/` ([`DESIGN.md`](../layers/DESIGN.md)) |
| A finished result about rules or every run | `Instances/<P>/Proofs/<M>/Main.lean`, with its own `[[layer]]` |
| A test, a counterexample or a witness run | `ConsensusLeanTest/<P>/<part>`; `ConsensusLeanWitness/` if one module needs so much memory that it can't build beside others on a 16 GB CI runner ([`checks.md`](checks.md#witness-library)) |

Then run `scripts/mk-roots.sh`, which adds the module to the generated root (for a witness, the command in
[`checks.md`](checks.md#witness-library)), and `python3 -I scripts/check-boundaries.py`:

- `FAIL[layer]`: no layer covers the file. Add its prefix to the layer it belongs to. Expect this in `ProtocolBlocks`,
  where many layers list single files. A new ePBS lemma needs no entry: every file under
  `Instances/EpbsGoldilocks/Lemmas` that no other layer lists is in `Lemmas.FG`, the layer above the basic lemmas.
- `FAIL[import]`: the import goes the wrong way. In the ePBS lemmas, if a listed module imports your new file, list the
  file in the same layer, provided its own imports allow it. Otherwise move the lemma down before you ask for an
  exception.
- `FAIL[entry]`: you imported a part of a finished result. Import its `Main`.

## Outside `ConsensusLean/`

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the certified statements, their proofs, and the comparison of
  the two.
- `ConsensusLeanTest/`: tests by layer and by part of each protocol, and the pins of statements and axioms. `lake
  test` builds it. [`scenario-coverage.md`](scenario-coverage.md) says which test covers which premise.
- `ConsensusLeanWitness/`: witness runs that need too much memory for the default checks; the nightly CI run builds them.
- `layers/`: the layered model, from which `Solution` proves the certified theorems ([`DESIGN.md`](../layers/DESIGN.md)). It is
  a library of the root package, which `scripts/check.sh` builds and checks whole.
- `specs/<protocol>/tex/`: the protocol text and its claims. [`goldilocks-mapping.md`](goldilocks-mapping.md) and
  [`epbs-goldilocks-mapping.md`](epbs-goldilocks-mapping.md) lead from a claim to its Lean statement.
- `scripts/`: the checks and their fixtures ([`checks.md`](checks.md)). `scripts/module-cones.py` lists the importers
  of a module.
- An earlier Lean model of Goldilocks is kept outside the tree, at [`archive/` of
  `79cdddc8`](https://github.com/ethlabs-org/verified-consensus/tree/79cdddc8e8e4c981211076da0ab1e7ee0bac1a25/archive).

## Changing validator sets

The last two statements of `Challenge.lean` are about this case, and nothing above needs these folders. The files of
the first five rows are protected: a change to them needs the commit lines and the snapshot of a protected file.

| Folder under `ConsensusLean/` | What it is for |
|---|---|
| `Spec/Dynamic` | What a correct protocol guarantees while its validator set changes. Names no protocol and no finality gadget: a protocol shows its validator sets through a `SetView`. |
| `Instances/Goldilocks/TableRule` | Ways of changing the set of a protocol that holds a Goldilocks node, where the node is in the state, and the sets it shows. Shared by both protocols. |
| `Instances/Goldilocks/DynastyRule` | The one certified way of changing it, dynasties, and the certified Goldilocks statement (`Dynamic.lean`) |
| `Instances/EpbsGoldilocks/TableHost.lean` | Where the ePBS state holds its node |
| `Instances/EpbsGoldilocks/DynastyCorrect.lean` | The certified ePBS statement |
| `Instances/Goldilocks/Milestones/TableRule`, `Instances/EpbsGoldilocks/Milestones/TableRule` | The certified statements with any policy in the place of dynasties, an older vocabulary for them, written around a Goldilocks node, and weak subjectivity (`Checkpoint.lean`). Not certified, not trusted. |
| `Instances/Goldilocks/{Lemmas,Proofs}/TableRule`, `Instances/EpbsGoldilocks/Lemmas/TableRule` | Lemmas for every policy that hands over and settles (`Lemmas/TableRule/Policy.lean` in Goldilocks) |
| `Instances/Goldilocks/Lemmas/DynastyRule` | Dynasties hand over and settle |
| `Instances/Goldilocks/{Milestones,Lemmas}/JointRule`, `Instances/EpbsGoldilocks/Milestones/JointRule` | A second policy, the joint handover: its definition, its statements, and that it hands over and settles. Not certified, not trusted. |
| `Slots/Policies.lean` in `layers/ConsensusLeanLayers/` | Both statements hold for every policy that hands over and settles; `Slots/CertifiedDynamic.lean` next to it applies this to dynasties |

These folders may import the fixed-set ones, never the other way round, not even through another module. The entry
`static` under `[[independence]]` in `boundaries.toml` lists them, and every other library module is checked against
that list. So a new folder that imports one of them fails the check until it is added there. The tests, the witness
library and `Solution.lean`, which collects the proofs of all certified statements, are exempt.
