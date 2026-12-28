# Change a protocol rule

How to change one rule of Goldilocks or ePBS with a fixed validator set: which files change, how to find them, and
which checks to run. [`layout.md`](layout.md) explains the folders. Paths that start with `Spec/`, `Lemmas/` or
`Milestones/` are under `ConsensusLean/Instances/Goldilocks/`, unless the text says ePBS.

**What it costs.** A rule change is mostly proof work, and its size is hard to predict. Past changes to one rule took
from a handful of Lean files to about fifty. A change to what a message carries, to the execution model or to the
finality gadget can touch hundreds, because both protocols and all their regimes are proved over it. In one typical
change of the voting rule, about half of the library files that had to change did not mention the rule by name. So
plan to find them from broken proofs as well as by searching.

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

The text often states a rule more than once. Search all TeX files, the claims and the notes on the Lean model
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
python3 -I scripts/rule-leaks.py --list tryVote          # files, tests included, that unfold the rule
git grep -lw tryVote -- ConsensusLean ConsensusLeanTest  # every file that names it
python3 -I scripts/module-cones.py usage ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote   # who uses each lemma of a file
```

**Follow the consequences, not only the name.** Most files that name a rule use facts that stay true. The ones that
break use what the rule guarantees, often two or three lemmas away. So:

1. Open the files that unfold the rule. They state its cases, and their header says which definition a change affects.
   For voting that is `Lemmas/AC/TryVote.lean`: when a node votes is `VoteReady`, with the early-vote test in
   `HeadReady`, and what it votes for is `voterHead`. Such definitions repeat the rule for the proofs, so change them
   by hand too.
2. Search for those definitions, and note each lemma whose conclusion your change makes false. For the early vote that
   is `cast_proposal` in `Lemmas/AC/Ready.lean`. Often only a part of the conclusion becomes false, and users of the
   other part need no change.
3. Run `module-cones.py usage` on that lemma's file to list its users, and repeat for each user whose own conclusion
   becomes false.

This finds the tests and the start of the proof repair, but often less than half of the library files. Once you have
changed the definition, Lean names the others:

```sh
python3 -I scripts/broken-proofs.py <built checkout>     # every proof that the present state breaks, in one pass
```

`<built checkout>` is a second checkout, at the commit that you started from. Build it with
`LAKE_RESTORE_ARTIFACTS=true lake build`. **The list shows what the present state breaks, not everything that the change
will need:** each lemma that you restate breaks its own users. For one change it named 12 files, and the finished commit
edited 60. The list is best effort. So run it after each change to a statement, repair or restate what it lists, and run
it again.

`rule-leaks.py` knows the rules listed in `scripts/rule-contracts.toml`; if you add or rename a lemma that states what
a rule does, update it there.

## 4. Repair the proofs from the bottom up

First decide which statements change, then let a tool pass the change on (below), and repair the rest from the bottom
up. A build reports errors only in modules whose imports all build, so use the list of step 3 to see the others too.
Check a file with `lake build <module>`. This is the order of the lemma folders:

1. **The rule's own lemmas,** for the available chain in `Lemmas/AC/`: first those that say what one step does
   (`TryVote`, `HandlerFields`, `Contract/`), then those that say what a vote or a lock implies later (`VoteBranch`,
   `LockStore/`, `Steps/`). For the finality gadget most are in
   `ConsensusLean/ProtocolBlocks/Lemmas/{FGChain,FGStore}`, and a few in the Goldilocks folders of the same names.
2. **The node and later effects,** in `Lemmas/Compose/` and `Lemmas/Healing/`.
3. **The engine and the endpoint's suppliers,** in `Lemmas/Simulation/`, above all if messages, their order or a
   restart changed, and in `Lemmas/Obligations/`.
4. **Growing faults,** in `Lemmas/Growing/`: the same subjects again, then `Sleepy`, `Outage`, `Optimistic` and
   `Continuation`. Expect about as many files here as in all the steps before, and expect few of them to name the
   rule.
5. **ePBS,** in `ConsensusLean/Instances/EpbsGoldilocks/Lemmas/`, if step 2 said that it is affected.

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
lake env lean --run scripts/Refactor.lean param Consensus.Goldilocks.Healing.Growing.ACResetService@g arr Time --dry
```

For a new premise, name only the theorems whose own proofs need it; the tool finds the ones above. `--dry` only lists.
Choose the values that the list asks for, run the command with them and without `--dry`, then edit what is left by
hand. If the list shows that a parameter would enter most definitions of the model, put it into a record that they
already take instead. The tool refuses a new name that a declaration uses already, and a place that it cannot find; then
it writes nothing. Start from a clean checkout: if the tool is interrupted, some files can stay edited. **Its lists are
best effort:** build, and read the diff.

**Make two commits: the tool's, then yours.** The first contains exactly what the command wrote, and its message
contains the command and says that this commit need not build. The second contains the edits by hand, and builds. To
check that the first one is what the command wrote, run the command on its parent and compare:
`git diff --exit-code <first commit>`. **This does not replace the review of its diff:** the tool lists the files that it
edits, and a reviewer reads above all the edits of statements and of the trusted surface, which need their usual lines
in the commit message. If main has moved and the first commit conflicts, do not merge it: take main, build, run the
command again, and apply the second commit on top.

### Statements that become false

If an intermediate fact is no longer true, look for what is still true and enough for its users. Such facts are often
also stated in `Milestones/Statements/`. A rule change may make such a statement false, and then you must restate it:
say in the commit how the old and the new one differ, and update its test, its row in the mapping and its entry in the
claims. These statements are not protected, so this needs no `Trusted-surface:` line. Never weaken one that is still
true because its proof is hard. **`Statements/`, without `Milestones/` in front, is different: do not weaken anything
there.** If a statement there becomes false, stop and report it with a counterexample
([`CONTRIBUTING.md`](../CONTRIBUTING.md)).

## 5. Update the tests

`rule-leaks.py` also lists the tests that unfold the rule; search the tests for the definitions of step 3 as well. The
tests of a part are in `ConsensusLeanTest/Goldilocks/<part>/`; the concrete runs, such as those in `Refinement/` and
`Regimes/`, compute node steps, so they often change too. Add a test in which the old and the new rule give different
results. If you found a counterexample to an old lemma, keep it as a test.

## 6. Update the records and run the checks

- **Claims and mapping:** `specs/goldilocks/tex/goldilocks-claims.tex` (claims and their Lean names),
  `goldilocks-spec-lean-notes.tex` (differences between text and Lean), and
  [`goldilocks-mapping.md`](goldilocks-mapping.md). For ePBS: `claims.tex` and
  [`epbs-goldilocks-mapping.md`](epbs-goldilocks-mapping.md).
- **Cited names:** a declaration that the mapping or the roadmap names must be in `ConsensusLeanTest/Index.lean`.
- **New or moved files:** `scripts/mk-roots.sh`.
- **Snapshots** (`scripts/instance-spec-snapshot/`): `RUN_DIR="$(mktemp -d)" scripts/check.sh --update-snapshot`
  rewrites them and then fails on purpose. Review the difference: it must show your rule and nothing else.
- **Commit message:** a line `Trusted-surface: <what changes and why>` and a line `Fidelity read-back: PASS`, since
  `Spec/` is protected ([`AGENTS.md`](../AGENTS.md), "Trusted surface").
- **Checks:** `RUN_DIR="$(mktemp -d)" scripts/check-changed.sh` before the commit. A change to `Spec/` rebuilds most
  of the library. It usually also needs the witness build, on a machine with more memory:
  [`checks.md`](checks.md#witness-library) has a command that tells you.

## Keep the next rule change local

A rule change is expensive when hundreds of lemmas repeat something they do not use. In three expensive past changes,
about 70 to 85 percent of the edited statements only passed on a parameter or a premise. When you write or repair a lemma:

- **Ask only for what the proof uses.** The premises about a reset (`Healing.Growing.ResetPremisesUpTo`) used to ask for
  the delivery of finality votes, with its delay and release hold. Their lemmas used only the delivery of blocks and of
  the available chain's messages (`ACResetService`), so now the premises ask for that. Changing the release hold in the
  healing premises now edits 12 files; it used to edit 164.
- **Let a record carry what belongs to it.** The slot committees of a reset run used to be a parameter of every lemma
  about it. Now the record says that they exist, and a lemma that needs them reads `hp.K`. Changing which committees
  these premises count edits 5 files instead of 148. Do this only if no lemma must know that two records have the same
  committees, and leave a parameter in the statement if most conclusions mention it.

**This does not make every change cheap.** Each count covers one parameter in one set of premises, not a whole past
change. A new parameter for when a message or block must arrive would still pass through 358 declarations in 176 files,
because they all take the service that contains it; the tool of step 4 makes most of these edits. And a lemma about the
rule itself has to change with the rule.

To find candidates, look for a parameter that a premise names and that neither the rest of the statement nor the proof
mentions.

## If the proofs about changing validator sets break

Those proofs use the fixed-set ones, so a change can break them although your rule has nothing to do with them. Repair
them last. [`layout.md`](layout.md#changing-validator-sets) names their folders. No certified statement depends on
them, but the library must build as a whole.
