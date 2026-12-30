# Change a protocol rule

How to change one rule of Goldilocks or ePBS with a fixed validator set: which files change, how to find them, and
which checks to run. [`layout.md`](layout.md) explains the folders. Paths that start with `Spec/`, `Lemmas/` or
`Milestones/` are under `ConsensusLean/Instances/Goldilocks/`, unless the text says ePBS. Those that start with `Slots/`,
`Combined/`, `Check/` or another folder of the layered model are under `layers/ConsensusLeanLayers/`.

**Where the proofs are.** The library (`ConsensusLean/`) proves what each rule does in one step, and that the engine runs
the node. The layered model (`layers/`) has the arguments over many slots: why the chain is safe, live and recovers. It
states each protocol a second time *on paper*, as short rules about slots and votes, and `Slots/` proves that a run of the
engine is a run on paper. So most rule changes touch three places: the rule, its version on paper, and the step between
the two. The certified theorems follow from both parts, in `Slots/{Certified,CertifiedOccurs,CertifiedDynamic}.lean`.

**What it costs.** A rule change is mostly proof work, and its size is hard to predict. If the paper version need not
change, only the library lemmas about the rule and the files of `Slots/` that use them do. If it changes, its claims have
to be proved again. A change to what a message carries, to the execution model or to the finality gadget reaches most
files, because both protocols are proved over it. Many files that break do not mention the rule by name. So plan to find
them from broken proofs as well as by searching.

## 1. Change the text, then the definition

Change the protocol text first, then the Lean definition so that it says the same.

| Part | Lean definition | Protocol text (`specs/goldilocks/tex/`) |
|---|---|---|
| Blocks, parameters, the frame | `Spec/Common/`, `Spec/Frame.lean` | `shared/composition.tex` |
| Finality gadget: attestations, chain state, store, slashing | `Spec/FG/` | `shared/fg.tex` |
| Votes, vote receipt, proposal, tick, choice of finality source | `Spec/AC/Actions.lean` | `goldilocks-spec.tex`, "Node actions" |
| Which votes count, declared votes | `Spec/AC/Views.lean` | "Votes and views" |
| Locks | `Spec/AC/Locks.lean` | "Locks" |
| Head | `Spec/AC/ForkChoice.lean` | "Fork choice" |
| Confirmation | `Spec/AC/Confirmation.lean` | "Confirmation" |
| Slots, windows and protocol switches | `Spec/AC/Schedule.lean` (`ACParams`) | "Schedule" |
| Joining and restart | `Spec/AC/Restart.lean` | "Joining and restart" |
| How the node combines both parts | `Spec/Node/` | `shared/composition.tex`, "Node" |
| Messages, signing roles, what runs at a tick | `Spec/Engine/`, `Family.lean`; the proofs also use `Milestones/AsChainShape.lean` | `shared/composition.tex` |

The text often states a rule more than once, and a number in more than one form (see [below](#if-the-rule-contains-a-number)). Search all TeX files, the claims and the notes on the Lean model
included, and the Lean docstrings for the old rule.

For ePBS, the available chain is in `ConsensusLean/Instances/EpbsGoldilocks/Spec/` and the text in
`specs/epbs-goldilocks/tex/spec.tex`, with the same section names.

If the rule should be a choice, add a field to `ACParams`, or to `Setup` (`Spec/Engine/Node.lean`), with the old rule
as its default. This does not save proof work by itself: the certified Goldilocks statements hold for every `Setup`
with the stock quorum rule, so the proofs must cover every value of the new field.

Read the changed definition back into prose and compare it with the text before you repair proofs. These files are
protected: your commit must say what changed and that the comparison passed (step 6).

## 2. Check the other protocol

ePBS uses the Goldilocks finality gadget, frame, node and parameters directly, so a change there changes ePBS too. The
node takes the available chain as an argument, and ePBS passes its own: a change to a Goldilocks vote, lock, fork
choice or confirmation rule leaves ePBS as it was, and the two protocols then differ. Decide whether they should.

- To see whether ePBS uses a definition, search for its name in `ConsensusLean/Instances/EpbsGoldilocks`. Check the
  namespace of what you find: ePBS has definitions of its own with the same last name.
- The ePBS counterparts are in `ConsensusLean/Instances/EpbsGoldilocks/Spec/`: `AC.lean` (voting is `tryHead`, locks
  are `veto` and `unlock`), `ForkChoice.lean` and `Confirmation.lean`.
- Record a deliberate difference in [`decisions.md`](decisions.md#epbs-model-choices), "ePBS model choices".

## 3. Find what depends on the rule

```sh
python3 -I scripts/rule-leaks.py --list tryVote          # library files and tests that unfold the rule
git grep -lw tryVote -- ConsensusLean layers ConsensusLeanTest  # every file that names it
python3 -I scripts/module-cones.py usage ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote   # who uses each lemma of a file, layers included
```

**Follow the consequences, not only the name.** Most files that name a rule use facts that stay true. The ones that
break use what the rule guarantees, often two or three lemmas away. So:

1. Open the files that unfold the rule. They state its cases, and their header says which definition a change affects.
   For voting that is `Lemmas/AC/TryVote.lean`: when a node votes is `VoteReady`, with the early-vote test in
   `HeadReady`, and what it votes for is `voterHead`. Such definitions repeat the rule for the proofs, so change them
   by hand too.
2. Search for those definitions, and note each lemma whose conclusion your change makes false. For the early vote these
   are in `Lemmas/AC/VoteBranch.lean`, and `Slots/TodayRunVote.lean` compares `VoteReady` with the rule on paper. Often
   only a part of a conclusion becomes false, and users of the other part need no change.
3. Run `module-cones.py usage` on that lemma's file to list its users, and repeat for each user whose own conclusion
   becomes false.
4. Find the rule on paper in the table of step 4 and decide whether it changes too.

This finds the tests and the start of the proof repair, but not all files. Once you have changed the definition, Lean
names the others:

```sh
python3 -I scripts/broken-proofs.py <built checkout>     # every proof that the present state breaks, layers included, in one pass
```

`<built checkout>` is a second checkout, at the commit that you started from. Build it with
`LAKE_RESTORE_ARTIFACTS=true lake build ConsensusLean ConsensusLeanLayers`. **The list shows what the present state breaks,
not everything that the change will need:** each lemma that you restate breaks its own users. The list is best effort. So
run it after each change to a statement, repair or restate what it lists, and run it again. Do not edit the checkout while
it runs. On 2 CPUs with `-j 1` it took 23 minutes for a changed definition of both protocols.

`rule-leaks.py` knows only the rules listed in `scripts/rule-contracts.toml`, such as `optimisticConfirmation` for early
confirmation; for any other name use `git grep`. If you add or rename a lemma that states what
a rule does, update it there.

## 4. Repair the proofs from the bottom up

First decide which statements change, then let a tool pass the change on (below), and repair the rest from the bottom
up. A build reports errors only in modules whose imports all build, so use the list of step 3 to see the others too.
Check a file with `lake build <module>`. Follow this order:

1. **The rule's own lemmas,** for the available chain in `Lemmas/AC/`: first those that say what one step does
   (`TryVote`, `HandlerFields`, `Contract/`), then those that say what a vote or a lock implies later (`VoteBranch`,
   `LockStore/`, `Steps/`). For ePBS they are in `ConsensusLean/Instances/EpbsGoldilocks/Lemmas/AC/`. For the finality gadget
   most are in `ConsensusLean/ProtocolBlocks/Lemmas/FG/`, and both protocols use them.
2. **The rest of the library that uses them:** the node in `Lemmas/Compose/`, the engine in `Lemmas/Simulation/`, above all if
   messages, their order or a restart changed, and the same subjects for growing faults in `Lemmas/Growing/`. For ePBS these
   are the other folders of its `Lemmas/`, such as `Service` and `Healing`.
3. **The rule on paper,** if it changes. The table names its file. Change the text first and read it back, then prove its
   claims again: the files of `Check/` that use its definitions (`git grep -lw <definition> -- layers`), up to
   `Check/All.lean`, which lists the claims of all levels. The example runs in `Check/` compute with the rule and may need
   other votes.
4. **The step from the engine,** in `Slots/`. Each file compares one thing in the engine with the same thing on paper, and
   its title says which. The files whose names start with `Epbs` are about ePBS, the others about Goldilocks or about both.
5. **The certified theorems.** Build `ConsensusLeanLayers` and `Solution`. `lake build` alone builds neither.

| Rule | On paper | The step from the engine |
|---|---|---|
| When a node votes, and for what | `Combined/TodayCalls.lean` | `Slots/TodayRunVote`; ePBS `EpbsVoteCall`, `EpbsVoter` |
| Head | `Walk/Rule.lean`; ePBS `Combined/TodayEpbs.lean` | `TodayRunHeads`; ePBS `EpbsWalk`, `EpbsHeads` |
| Result of a slot and its locks | `Combined/TodayLocks.lean` | `TodayRunResults`, `TodayRunCount`; ePBS `EpbsResults`, `EpbsStock` |
| Giving up a lock | `GiveUp/Rule.lean` | `TodayRunLocks`; ePBS `EpbsLocks` |
| Early confirmation | `Optimistic/Rule.lean` | `TodayRunCheck`; ePBS `EpbsResults` (`select_allowed`, `select_must`), then `EpbsMust`, `EpbsRecord`, `EpbsAsks` |
| Votes of the payload committee | `Combined/TodayEpbsMembers.lean` | ePBS `EpbsPayload`, `EpbsReporting` |
| What a block does to finality | `Finality/Gadget.lean`, `Combined/TodayFinality.lean` | `ChainMoves`, `NamesMoves`; ePBS `EpbsMoves` |
| What honest validators sign for finality | `Combined/TodayFinality.lean` | `TodayRunSigns`; ePBS `EpbsSignRules` |
| What a user reads | `Chain/Output.lean` | `TodayRunOutput`, `TodayRunLedger`; ePBS `EpbsShows`, `EpbsLedger` |
| Messages, relay, restart | not on paper; for nodes `Combined/TodayCalls.lean` | `TodayCasts`, `TodayBlocks`, `TodayAdmits`; ePBS `EpbsSent`, `EpbsRelay` |

**An example.** Raise the threshold of early confirmation in Goldilocks from three quarters of the committee to four fifths
(`optimisticSelect`). No proof in the library breaks. In the layers one file does, `Slots/TodayRunCheck.lean`, because on paper
the threshold is still three quarters. So do two tests: `GradedVeto`, which computes with the threshold, and
`EpbsGoldilocks/Projection`, which compares the rules of the two protocols. The rule on paper is `ThreeQuarters` in
`Optimistic/Rule.lean`. ePBS uses it too, so either both protocols change or the threshold becomes a parameter there.

[`layers/TODAY.md`](../layers/TODAY.md) explains the step from the engine, and [`layers/DESIGN.md`](../layers/DESIGN.md) the
levels and the rules for changing them. A change of `Generic/` has to work for Simplex and the longest chain too.

### Edits that only pass something on

When a statement gets or loses a parameter or a premise, most of the edits only repeat that in the statements above it.
`scripts/Refactor.lean` makes these edits, and lists the places where a person has to decide. **For most changes it has
nothing to do:** in the 20 commits that edited the most declarations, about a quarter of those edits were of this kind,
and most of them in a few commits. It does not help where the argument of a proof changes.

| What changes | Operation |
|---|---|
| A structure or definition gets a parameter | `param <Decl[@binder]> <name> <type>` |
| Theorems need one more premise | `premise <name> <Theorem:type>..`, with the name `[]` for an instance |
| A theorem no longer needs a premise or parameter | `drop <Theorem@parameter>..` |
| A structure or definition loses a parameter | `drop <Decl@parameter>..` |

```sh
LAKE_RESTORE_ARTIFACTS=true lake build    # it reads the built library, so run it before you edit
lake env lean --run scripts/Refactor.lean param Consensus.EpbsGoldilocks.ACService@b arr Time --dry
```

For a new premise, name only the theorems whose own proofs need it; the tool finds the ones above. `--dry` only lists.
Choose the values that the list asks for, run the command with them and without `--dry`, then edit what is left by
hand. If the list shows that a parameter would enter most definitions of the model, put it into a record that they
already take instead. The tool refuses a new name that a declaration uses already, and a place that it cannot find; then
it writes nothing. Start from a clean checkout: if the tool is interrupted, some files can stay edited. **Its lists are
best effort:** build, and read the diff. With `--lib=ConsensusLeanLayers` it edits the layers instead of the library, so
a change that reaches both takes two runs, the library first.

**Make two commits: the tool's, then yours.** The first contains exactly what the command wrote, and its message
contains the command and says that this commit need not build. The second contains the edits by hand, and builds. To
check that the first one is what the command wrote, run the command on its parent and compare:
`git diff --exit-code <first commit>`. **This does not replace the review of its diff:** the tool lists the files that it
edits, and a reviewer reads above all the edits of statements and of the trusted surface, which need their usual lines
in the commit message. If main has moved and the first commit conflicts, do not merge it: take main, build, run the
command again, and apply the second commit on top.

### Statements that become false

If an intermediate fact is no longer true, look for what is still true and enough for its users. Such facts are often
also stated in `Milestones/Statements/`. Those of the layers are in files whose names end in `Obligations`, in the file of
the rule itself, and in the files that say what users see, such as `Slots/EarlyInclusion` and `Slots/EpbsIncluded`. A rule change
may make such a statement false, and then you must restate it: say in the commit how the old and the new one differ, and
update its test, its row in the mapping and its entry in the claims. These statements are not protected, so this needs no
`Trusted-surface:` line. Never weaken one that is still true because its proof is hard. **`Statements/`, without
`Milestones/` in front, is different: do not weaken anything there.** If a statement there becomes false, stop and report
it with a counterexample ([`CONTRIBUTING.md`](../CONTRIBUTING.md)).

## 5. Update the tests

`rule-leaks.py` also lists the tests that unfold the rule; search the tests for the definitions of step 3 as well. The
tests of a part are in `ConsensusLeanTest/Goldilocks/<part>/`; the concrete runs, such as those in `Refinement/` and
`Regimes/`, compute node steps, so they often change too. Add a test in which the old and the new rule give different
results. If you found a counterexample to an old lemma, keep it as a test.

### If the rule contains a number

Raising a threshold from three quarters to four fifths shows what a search for the old words misses:

- **The number has several forms.** Three quarters is also `3n/4`, `4|S| ≥ 3n`, `3 * committeeSize ≤ 4 * …` and, seen from the
  other side, `β < 1/4`, "less than a quarter faulty" or a bare `4`, as in `HeadFaultBound … 4`. Search the protocol texts,
  the library, the layers and the tests for each form.
- **Tests can go stale without breaking.** Some write the number themselves and still build, but no longer test the rule: 75 of
  100 votes were enough before, and are not any more. Check for each example that it is still on the intended side.
- **The witness library has its own copies**, for example in `ConsensusLeanWitness/EpbsGoldilocks/Healthy/Walk.lean`. `check.sh`
  doesn't build it, so a mistake there shows only in the nightly `full` run.

## 6. Update the records and run the checks

- **Claims and mapping:** `specs/goldilocks/tex/goldilocks-claims.tex` (claims and their Lean names),
  `goldilocks-spec-lean-notes.tex` (differences between text and Lean), and
  [`goldilocks-mapping.md`](goldilocks-mapping.md). For ePBS: `claims.tex` and
  [`epbs-goldilocks-mapping.md`](epbs-goldilocks-mapping.md).
- **Other documents:** search `docs/` and `layers/*.md` for the old rule, for example `decisions.md` and `OPTIMISTIC.md`.
- **Cited names:** a declaration that the mapping or the roadmap names must be in `ConsensusLeanTest/Index.lean`.
- **New or moved files:** `scripts/mk-roots.sh`.
- **Snapshots** (`scripts/instance-spec-snapshot/`): `RUN_DIR="$(mktemp -d)" scripts/check.sh --update-snapshot`
  rewrites them and then fails on purpose. Review the difference: it must show your rule and nothing else.
- **Commit message:** a line `Trusted-surface: <what changes and why>` and a line `Fidelity read-back: PASS`, since
  `Spec/` is protected ([`AGENTS.md`](../AGENTS.md), "Trusted surface").
- **The notes of the layers:** `layers/CERTIFIED.md` and `layers/CERTIFIED-EPBS.md` compare the numbers and guarantees with the
  certified ones, and `layers/TODAY.md` lists what stands for what.
- **Checks:** `RUN_DIR="$(mktemp -d)" scripts/check-changed.sh` before the commit. It follows a change through the layers to
  `Solution`, and builds all layers if one of them is reached. A change to `Spec/` rebuilds most of the library. It usually also needs the witness build:
  [`checks.md`](checks.md#witness-library) has a command that tells you.

## Keep the next rule change local

A rule change is expensive when many lemmas repeat something that they do not use. When you write or repair a lemma:

- **Ask only for what the proof uses.** A lemma that needs blocks to arrive should not ask for a premise about the
  delivery of all messages. Otherwise it changes whenever anything about messages does.
- **Let a record carry what belongs to it,** instead of a parameter of every lemma about it. Do this only if no lemma must
  know that two records have the same value, and leave a parameter in the statement if most conclusions mention it.
- **Compare one thing at a time in `Slots/`.** A file there that states only that the engine and the paper version agree
  about locks does not change with the head.
- **Argue about slots on paper, not in the engine.** An argument over several slots that is made about engine runs has to be
  made again for each protocol, and changes with every message.

**This does not make every change cheap.** A lemma about the rule itself has to change with the rule.

To find candidates, look for a parameter that a premise names and that neither the rest of the statement nor the proof
mentions.

## If the proofs about changing validator sets break

Those proofs use the fixed-set ones, so a change can break them although your rule has nothing to do with them. Repair
them last. [`layout.md`](layout.md#changing-validator-sets) names their folders, and in the layers they are the files
`Slots/Changing*`, `Slots/Policies` and `Slots/CertifiedDynamic`. Two certified theorems depend on them, but none about a
fixed set does.
