# Report: small protocols linked by steps

The prototype is `ConsensusLeanTest/Layers/Steps`, measured as `layers/TEST.md` asks. No `sorry`, no axiom beyond the
three standard ones. Every obligation of G1 to G5 and E1 to E7 is also proved, in the folder `Check`, which is not
part of the design and not measured. Only the claims of the two protocols of Part A are unproved.

## The structure

A level of the available chain is a record of three parts: how votes count (`size`), which blocks bind a node's vote
(`locks`, a function of what the node itself wrote down), and what a node does with proposals (`ballot`). The chain is
written once for any parts. The proofs know a part only by its contract (`Chain/Contracts`): five facts about locks,
three about counting, three about ballots. A contract is the loosest protocol that the proofs allow, and each level is
one way to refine it.

A more detailed level is linked by a step that maps its runs to runs of the simple level. The step from nodes to the
paper level (`Node/Step`) holds for any parts. Each part has its own small machine at the node level, so a new lock
rule needs a new lock keeper, and one obligation about that keeper alone, without a network.

**A feature is not a step.** A protocol with fast locks does not refine the protocol without them, since a node with a
fast lock casts votes that the other protocol forbids. So features are parts, and only added detail is a step.

**Liveness and timing carry over a step**, because the claims are bounded and speak of good slots. A step owes that a
good slot in detail is a good slot in the simple run, and that deadlines fit.

## Reading

| Level | Code lines | Files | | Level | Code lines | Files |
| --- | --- | --- | --- | --- | --- | --- |
| Problem alone | 101 | 2 | | E1 fast locks | 189 | 7 |
| Problem with the execution model | 670 | 10 | | E2 weights | 174 | 7 |
| The same, changing validator set | 754 | 12 | | E3 lifetime | 166 | 6 |
| Simplex, longest chain | 203, 166 | 3 | | E4 two proposers | 165 | 6 |
| **G1 paper level** | **164** | **6** | | E5 fast locks and weights | 198 | 8 |
| G2 nodes | 233 | 7 | | E6 all but fast locks | 173 | 7 |
| G3 finality | 210 | 8 | | E7 nodes, weights, lifetime | 257 | 9 |
| G4 ePBS | 205 | 6 | | | | |
| G5 changing validator set | 88 | 4 | | | | |

G1 did not grow through G2 to G5 and E1 to E7, and there are no leaks. A reader of G2 does not read G1's run: the two
share the votes and the claims. The one file of `Refinement/Paper` has 107 code lines by the same count, finality
included. So the split costs a reader of G1 about 60 lines and five more files.

## Change

| Step | New files | New lines | Edits to earlier files | New or changed modules, seconds to build |
| --- | --- | --- | --- | --- |
| E1 fast locks | 4 | 163 | none | 4, 4.1 s |
| E2 weights | 3 | 65 | none | 3, 3.5 s |
| E3 lifetime | 4 | 99 | none | 4, 4.5 s |
| E4 two proposers | 4 | 92 | none | 4, 4.3 s |
| E5 combine E1 and E2 | 2 | 54 | none | 2, 3.5 s |
| E6 combine all four | 3 | 96 | none | 3, not timed |
| E6 take out E1 | 0 | +18 −44, one file of 18 lines deleted | the two files of the combination | 2, 3.4 s |
| E7 at the node level | 4 | 99 | none | 4, 4.8 s |

No extension edits a file that another level reads. Dependents of the files that would hurt, of 65 modules: `Chain/Votes`
55, `Chain/Claims` 43, `Chain/Run` 36, `Paper/SlowLocks` 25, `Chain/Contracts` 23. `Chain/Votes` is imported so widely
because it holds the definition of a majority. An edit of its interface rebuilds the whole prototype, 56
modules, in 34 s on 2 cores.

**What was prepared in Part B**, and so is not free: `size` (for E2), sets of proposals instead of one (E4), `builds`
and the slot and node arguments in a ballot (G4), `enough` in the finality gadget (G5), and two numbers `hold` and
`life` in the outage contract (E6). E1 showed that the outage contract must be about any part of the locks, not about
the locks of the level. I changed Part B for that, and redid E1 on top.

## Obligations

`Chain` stands for the five obligations about the chain: `CountingWorks`, `HeadsExist`, `StartWorks`, `RecoveryWorks`,
`OutageWorks`. G1 adds `NumbersCount`, `SlowLocks`, `SlowLocksBacked`, `OneProposal`.

| Step | Same | General | Again | New |
| --- | --- | --- | --- | --- |
| G2 nodes | all of G1 | | | `NodesFollow`, `OutcomesAgree`, `SlowKept` |
| G3 finality | all of G1 | | | `ConflictShows`, `TwoThirdsMeet`, `LocksStay` |
| G4 ePBS | `NumbersCount` | `Chain`, `SlowLocks`, `SlowLocksBacked` (any type of blocks) | `PayloadBallot` | `PayloadsGetIn` |
| G5 changing set | all of G1, `LocksStay` | `ConflictShows` (any quorum rule) | `WeightsMeet` | |
| E1 fast locks | the four of G1 | `Chain` without `RecoveryWorks`, which E1 does not claim | | `FastLocking`, `FastBacked`, `SlowSteady` |
| E2 weights | `SlowLocks`, `OneProposal` | `Chain`, `SlowLocksBacked` (any `size`) | `WeightsCount` | |
| E3 lifetime | `NumbersCount`, `OneProposal` | `Chain` (any lock rule) | `ShortLocking`, `ShortBacked` | |
| E4 two proposers | the other three of G1 | `Chain` (any ballot) | `TwoProposals` | |
| E5 | `SlowLocks`, `OneProposal`, `SlowSteady`, `WeightsCount` | `Chain`, `FastLocking`, `FastBacked`, `SlowLocksBacked` (any `size`) | | |
| E6 | those of E2, E3, E4 | `Chain`, `FastLocking`, `FastBacked` (any lock rule below) | `ShortSteady` | |
| E7 | those of E2 and E3 | `Chain`, `NodesFollow`, `OutcomesAgree` (any parts) | `ShortKept` | |

*General* was paid for in Part B. The reader of G1 meets `size`, `locks` and `ballot`, about 25 lines. The prover of the
simple level uses three laws of `size` where `PaperProof` uses facts about cardinalities, and the contract of a lock
where it unfolds the lock. The proofs did not get longer: `Check/Chain` proves all nine obligations of G1
in 21 KB, against 25 KB for `PaperProof`, which has finality too.

The reasons for *again*:

* `WeightsCount`, `WeightsMeet`: that two sets which are large enough meet is shown by adding weights, not numbers.
* `ShortLocking`, `ShortBacked`: the window of slots in which a lock binds enters the step that finds a common slot of
  two locks, and the step that finds a good slot under a lock of the outage. With `l = k` they are the old ones.
* `ShortSteady`: the same common slot, for a fast and a slow lock.
* `TwoProposals`, `PayloadBallot`: that a vote is never below the head is a check of each case of the voting rule.
* `ShortKept`: a different filter decides which locks are dropped.

The checked proofs show what this costs: 2 lines for `WeightsCount`, 25 for the two about short locks, 11 for
`TwoProposals`, 9 for `ShortSteady`, 73 for the three of fast locks, and 156 for a lock keeper. The step from nodes, for
any parts, takes 439 lines once.

## Making a level

E5 is a level of 31 lines, of which the protocol is 5 and the claims 5, and a glue of 23. E6 is 33 and 45 lines, and one
obligation of 18. The glue is longer because a fast lock may outlive a slow one there (`c > l`). Taking fast locks out
changes one line of the protocol. The claims change too: recovery holds again.

## Claims, decisions and where the test was too strict or too weak

* **G1, G2, G3**: all claims as in `Refinement/Paper`, on every run. `Paper.anchor` gives them back for every
  `Paper.Run`. `Paper.problem` shows that G1 solves the generic problem as an available and a stable ledger.
* **E1**: that all who may vote are in the committee is not needed, so it is not assumed.
* **E4**: that a slot has at most two proposers is not needed either.
* **E6**: `c` and `l` are independent, both at most `k`.
* **G4** needs one named condition for progress: nodes agree on which payloads came.
* **G5** needs one for accountability: two blocks with which one height can be left have a validator set in common. A
  rule for changing sets has to ensure it, and none is given here.
* `measure.py` counts an `abbrev` as an obligation, so it says 4 for E1 where there are 3. `measure.py rebuild` fails on
  a target that does not exist at both revisions, and counts nothing if the files were built before. The seconds above
  come from deleting the output of the step's modules and building them.

## G6: today's certified model

| Part of `Instances/Goldilocks` | What becomes of it |
| --- | --- |
| `Family`, `Spec/Engine` | Stay as they are: a system of `Generic/Model` |
| `Spec/FG` | Stays. Its quorum test becomes `enough`; `TableRule` and `DynastyRule` are then instances |
| `ACInterface`, `NodeState`, `Spec/Node` | Stay. They already separate the two parts |
| `AC/Locks`: `addLocks`, `fastExpiry`, `liveLocks`, `unlock` | Become one lock keeper with a step. `fastExpiry` needs a fast rule that depends on earlier fast locks, which `withFast` does not cover |
| `AC/Views`: `mergedVoteView`, `OnlyProposal`; `AC/Actions`: `tryVote`, `acProposal` | Become a ballot |
| `AC/ForkChoice`: `headScore`, `headEligible`; `AC/Confirmation`: `confirmationScore` | Take the count as an argument |
| `getHead`, `getAnchor` | Change: they walk a tree that finality restricts. See the weakest points |

All seven certified statements can keep their exact text. `Model.same` proves that the new definition of correctness is
equivalent to the present one, for every protocol.

## Leaks

1. `Leaders` leaves the definition of correctness and becomes a `Draw`, which a family supplies and which sees only the
   environment and who was drawn. 2. `committee`, `βK` and `committeeAhead` go there too. 3. `slow` stays in the
   execution model. 4. The numbers are split by guarantee. 5. A changing validator set supplies two other arguments, and
   the guarantees keep their text. 6. There is one statement of the problem, above the execution model.

Simplex needed no edit. The longest-chain protocol forced one: every guarantee is now claimed on its own.

## Dead ends

* A feature as a refinement of the level without it: false, see above.
* A second generic theory of state machines with fairness. The bounded claims make it unnecessary, and projecting runs of
  composed machines is where another project needed an unproved assumption.
* Combining lock rules by plain union. Two rules that are fine alone can hold conflicting locks. So a fast rule takes the
  rule below it as an argument, and asks of it that it is `Steady`.
* One contract for a level's locks as a whole: E1 then has to prove the outage claim for slow locks again.
* Blocks as the items that must get in. A block proposed before recovery is owed to nobody. Items are now what honest
  proposers include.

## Weakest points

1. **Finality does not act on the available chain here.** In today's protocol the finalized block and the viable
   branches limit the head and the locks. That is a fourth part, "which blocks are allowed", with its own contract, and it
   touches `IsHead` in `Chain/Votes`, on which 55 of 65 modules depend. I would settle it before any proof is ported.
2. **The shape of a majority is fixed** in `Chain/Votes`. Weights fit. Counting a validator that voted twice for every
   block, as today's protocol does, does not.
3. **The slot is fixed**: votes after 1 delay, results after 6. Confirmation before the end of a slot, or a second round of
   votes, needs another chain family and shares only the votes, the claims and the finality gadget.
4. **The contracts are strong.** Each lock rests on a result of the node. A lock taken from others' messages does not fit,
   and giving up a lock early breaks the third contract, so its outage claim would need another one.
5. **The slot steps at the paper level are given, not run.** A `Run` there is a record with rules, so that its rules can be
   met together is a separate question, which `Refinement/PaperExample` answers for G1 only.

## In ten sentences

A level is three small parts in one chain, and proofs see each part only through its contract. To add a feature, write
the new part, its level, its obligations against the contract, and ten lines of glue. Features that change how votes
count, what binds a vote, or what is done with proposals fit without touching a file. Features that change which blocks
are allowed, the timing inside a slot, or what a majority is do not fit, and mean an edit of a file that almost
everything imports. More detail is a step, proved once for all parts, and it carries safety, liveness and outages. The
weakest point is that finality does not limit the available chain. The contracts split the coming work: the chain, each
part, the step from nodes, each keeper, and finality can be proved by different people from the start. The step from
today's engine to nodes is the largest open piece and is not sketched here.
