# Report: small protocols linked by steps

The prototype is `ConsensusLeanTest/Layers/Steps`, measured as `layers/TEST.md` asks. No `sorry`, no axiom beyond the
three standard ones. Every obligation of G1 to G5, E1 to E7, S1, S2, D1 and D2 is also proved, in the folder `Check`,
which is not part of the design and not measured. Only the claims of the two protocols of Part A are unproved.

## The structure

A level of the available chain is a record of three parts: how votes are read (`Count`), which blocks bind a node's vote
(`locks`, a function of the node and what it wrote down), and what a node does with proposals (`ballot`). The chain is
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
| Problem alone | 101 | 2 | | E1 fast locks | 205 | 7 |
| Problem with the execution model | 670 | 10 | | E2 weights | 190 | 7 |
| The same, changing validator set | 754 | 12 | | E3 lifetime | 182 | 6 |
| Simplex, longest chain | 203, 166 | 3 | | E4 two proposers | 181 | 6 |
| **G1 paper level** | **181** | **6** | | E5 fast locks and weights | 214 | 8 |
| S2 nodes that restart | 249 | 8 | | E6 all but fast locks | 189 | 7 |
| G2 nodes | 253 | 8 | | E7 nodes, weights, lifetime | 280 | 10 |
| G3 finality | 227 | 8 | | S1 giving up a lock | 280 | 10 |
| G4 ePBS | 221 | 6 | | **D1 finality limits the chain** | **330** | **12** |
| G5 changing validator set | 89 | 4 | | **D2 the walk** | **214** | **7** |

G1 did not grow through G2 to G5 and E1 to E7. S1 and S2 then made it 9 lines longer, from 164, and D1 another 8. There
are no leaks. A reader of G2 does not read G1's run: the two share the votes and the claims. The one file of
`Refinement/Paper` has 107 code lines by the same count, finality included. So the split costs a reader of G1 about 75
lines and five more files.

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

None of E1 to E7 edits a file that another level reads. S1 and S2 do, see below. Dependents of the files that would
hurt, of 65 modules before S1: `Chain/Votes` 55, `Chain/Claims` 43, `Chain/Run` 36, `Paper/SlowLocks` 25,
`Chain/Contracts` 23. `Chain/Votes` is imported so widely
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

## S1 and S2, the two that came without warning

| Step | New files | New lines | Edits to earlier design files | Edits to earlier proofs in `Check` |
| --- | --- | --- | --- | --- |
| S1 giving up a lock, as first written | 4 | 171 | 7 files, +51 −23 | 3 files, +126 −61 |
| S2 nodes that restart | 6 | 208 | 12 files, +93 −91 | 5 files, +170 −157 |

Both edit files at the bottom, so both rebuild most of the prototype: S1 edits `Chain/Votes` (66 of 76 design modules,
34 s), S2 edits `Chain/Run` (45 modules, 24 s). This is the case that the parts were meant to avoid.

### S1

**What had to change below.** The rule looks at the votes that a node uses just before it votes, and a node wrote down
only results. So `Note` has a new field `used`, and the node machine records it. The outage contract also asked that a
lock stays once it is written. It now asks this only while all voters vote for the block (`Run.Armed`). No lock rule and
no level text changed.

| Same | General | Again | New |
| --- | --- | --- | --- |
| `NumbersCount`, `SlowLocks`, `SlowLocksBacked`, `OneProposal`, the obligations of E1 to E7 | `CountingWorks` | `OutageWorks` (weaker contract); `HeadsExist`, `StartWorks`, `RecoveryWorks` (a proposer's own votes); `NodesFollow`, `OutcomesAgree` (nodes record the votes used) | `HeldLocking`, `HeldBacked`, `HeldArmed` |

**The claims hold**: heads, safety and liveness without outages, and surviving an outage while the others are fewer than
half of each committee. That voters are in the committee is not needed.

**Recovery after an outage is not faster in general.** `NotFaster` gives, for every `k ≥ 2`, one run that both protocols
allow. There are five validators: two camps of two with conflicting slow locks, and one that is silent. All slots after
`k` are good and the others are fewer than half. Each camp sees two opponents of five, which is less than half, so
nobody gives up. The camps still vote for conflicting blocks in slot `2k`, the last slot that such a lock can bind.
`FasterIfAllTakeSides` says when it does help: if the whole committee is heard, and nobody votes for a common ancestor of
two conflicting blocks, then one of the two is given up in that slot. No upper bound on recovery with fast locks is
proved, with or without the rule: a stale fast lock may shape the next one.

### S2

**What the level is.** `Restart/Run` is a run of the chain with two things more: who restarts in a slot, and the state of
each node's lock keeper. A restart clears votes and results, and keeps locks with their last slots. There are no messages
and no clocks. G1's claims are repeated word for word.

**Is the direct step from G2 to G1 still a theorem?** Yes. `NodesWork.down` has the same statement as before and is now
two steps composed. E7 uses it unchanged.

**How much of the old link was reused.** `NodesFollow` and `OutcomesAgree` now lead to the new level and no longer mention
a lock rule. In their proof (`Check/Nodes`, 485 lines) 96 lines are new or changed, so about 80% stayed: all that says
what a node has received and noted. The part about locks was rewritten and is shorter. The rest of the link is
`RestartsFollow` (65 lines, any parts) and the keeper's own obligation, which gained one case.

**What had to change below.** The rules of `Chain/Run` took the locks from a node's notes. They are now
`Rules size ballot binds`, for any way to know the locks, and `Follows` is the old case. The lock keeper moved out of
`Node/Machine`, and says what a restart leaves.

| Same | General | Again | New |
| --- | --- | --- | --- |
| all of G1, E1 to E6 and S1, with small edits of the text for `Rules` | | `NodesFollow`, `OutcomesAgree`, `SlowKept`, `ShortKept` | `RestartsFollow` |

**What does not fit.** `Keeper.binds` does not see the votes used for the present vote, so a keeper for S1 needs one more
step at voting time. S1 therefore stops at the paper level.

## D1 and D2, two rules of today's Goldilocks

| Step | New files | New lines | Edits to earlier design files | Edits to earlier proofs in `Check` | Rebuild |
| --- | --- | --- | --- | --- | --- |
| D1 finality and the chain limit each other | 6 | 302 | **33 files, +239 −147** | 6 files, +238 −179 | `Chain/Run`: 55 of 87 modules, 28 s |
| D2 the walk | 4 | 156 | **none** | none (one import) | its own 4, 4 s |
| S1 again, on the general lock function | 1 | 29 | 6 files, +48 −56 | 2 files, +37 −115 | `Chain/Held`: 10, 7 s |

D1 paid for D2: it opened how a node reads votes. Without D1 first, D2 would have needed that part of the edits.

**What changed below.** A level now also names what a node finds in the votes of a slot, and which heads it may choose
(`Count`), and its locks may depend on the node. G1 to G5 and E1 to E7 use `byMajority` as before. The contracts of the chain
are now about one run, and are weaker: a lock may rest on the result of another node, a majority need only be followed
once it is *established* (a result of a good slot extends it, and all voters voted for it since), and heads must agree
only in good slots. The number `hold` is gone from the outage contract. 22 of the 33 files changed by three lines or
fewer.

### D1

The finalized block is a lock that no one can move. So the proofs of the chain did not need a new kind of object. Own
locks move back with every slot to the highest block that is allowed or not above the finalized block. A node reads its
frame off the chains it has: the finalized block of the greatest height, and the blocks on a chain that has got
furthest.

**Claims, all proved:** heads, safety from a good start, surviving an outage, and finality on the confirmed chain.
Liveness holds if nodes allow the same blocks. `Accountable` is unchanged, since it does not speak of the chain.

| What the chain needs | Where it comes from |
| --- | --- |
| Finalized blocks were locked by an honest node before | Follows from the rules of finality, if more than a third are honest (`FinalIsLock`) |
| The finalized block is allowed, and all allowed blocks extend it | Follows from how a node reads its frame |
| Finality does not leave the confirmed chain | Follows, by the chain's own induction |
| **An established block stays allowed**, if it is on one chain with the finalized block (`KeepsUp`) | **Assumed.** It says only that no other branch gets ahead in height |
| Nodes allow the same blocks | Assumed, for liveness only |

`KeepsUp` is needed. `NeedsKeepsUp` proves it with one honest validator and all slots good: its old votes for genesis
are put on another branch, which gets ahead, and the node leaves the block that it had confirmed. Today's proof has the
same premise, the height lead (K2) in `Compose.Clean`.

**Not claimed: recovery after a disturbance**, which G1 has. A block that was finalized in the disturbance binds for ever, and
a node may learn of it at any time. I expect that recovery fails without a premise about old votes, like (K0) and (K1) of
today's proof, but I have not checked this.

**One difference from today.** If no block at or above the finalized one has a majority, the result here is the finalized block,
and today there is none. Without this, the claim that every node confirms again after an outage needs one more premise.
It adds only locks on blocks that the finalized block extends.

### D2

Claims are those of G1, all proved. One thing is assumed: a node has the blocks of the votes that it counts.

| Law of the simple rule | With the walk |
| --- | --- |
| A head extends all locks | holds |
| A head extends every block that fits the locks and has a majority of those that voted once | holds: the child towards it always counts most, so ties do not matter |
| Nodes with the same votes have the same head | holds in good slots, where those who voted twice are fewer than half |
| Two blocks that count as heads are on one chain | **fails** (`TwoCandidates`, proved) |
| The head is a lock or has a majority | **fails** for those that voted once |

**Both rules are members of one family**: `Run.Chooses` with `HeadsAgree`. Before D1 the proofs used the last two laws,
which is why the old contract did not fit. If those who voted twice are more than half, every child counts, so the walk ends
only because a node has finitely many blocks.

### Obligations

| Step | Same | General | Again | New |
| --- | --- | --- | --- | --- |
| D1 | `NumbersCount`, `OneProposal`, `Accountable`; for the other levels their own obligations about locks and ballots | `CountingWorks` (any count) | `HeadsExist`, `StartWorks`, `RecoveryWorks`, `OutageWorks`, `LocksStay`, and all `Backed` ones (new contracts) | `MajorityChooses`, `FinalIsLock`, `FramedHeads`, `FramedChooses`, `FramedAgree`, `FramedLocks`, `NeedsKeepsUp` |
| D2 | `NumbersCount`, `SlowLocks`, `SlowLocksBacked`, `OneProposal` | the chain, but for `HeadsExist` | | `WalkChooses`, `WalkEnds`, `TwoCandidates` |
| S1 again | all others | | `HeldBacked`, `HeldArmed` | `MovingLocking` and `BothSound`, for `HeldLocking` |

D3 is in [map-steps.md](map-steps.md).

### Giving up as a function of any lock rule

**Yes, and it is now built.** `GiveUp.givingUp` takes any set of rules that write locks, and `Framed` uses the same function
with another reason to move. What stood in the way was the type of a lock rule. A set of blocks for each slot has
forgotten when each lock was written, and so which votes have moved it. It also hides whether a new lock was checked against
the moved locks or the old ones. In `Chain/Held` a rule says what it writes after a slot, given what the node holds, and for
how long. One function then keeps, moves and drops locks, and `MovingLocking` is proved once, for all sound rules and all
reasons to move. Two contracts are not general yet: that a lock stays (`Armed`) depends on the reason to move, and that no
lock is against the voters (`Backed`) on the rule. `slowLocks`, `shortLocks` and `withFast` still have the old type.

### What I would do differently

1. Write contracts about one run from the start, not about functions of a node's notes. Most of the edits of D1 are this.
2. Make *established* the central notion. With it, the proof from a good start is one induction instead of a case split.
3. Have one type of lock rule, what it writes, and one function that holds and moves locks. E1, E3, S1 and D1 are then a
   few lines each.
4. Let a level ask only for what the contracts use of its locks: each rests on a result, and some block stays locked. Then
   a run of today's model maps to it. Today's lemmas say that a lock is below a written one, not where it is.
5. Let each lock rule choose what a node writes down, so that a rule that needs one more fact edits nothing.
6. Keep steps for added detail only, and take one level at a time from the paper towards the node. S2 showed that a level
   put between two others costs little.
7. Start from today's rules, not from the simplest ones. D1 alone edited more design files than any other step.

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

1. **D1 has no recovery claim**, and rests on `KeepsUp`. A run that meets all rules of D1 and `KeepsUp` is not given, so it
   is not shown that they can be met together.
2. **S1, D1 and D2 stop at the paper level, and are not combined.** The node levels count by majority, and a lock keeper has
   no frame. D1 with the walk is the pair that today's protocol has. I expect a new obligation there, because today's walk
   goes on without a majority until it reaches an allowed block.
3. **The slot is fixed**: votes after 1 delay, results after 6. Confirmation before the end of a slot, or a second round of
   votes, needs another chain family and shares only the votes, the claims and the finality gadget.
4. **The contracts changed twice**, for S1 and for D1. They are now weaker, but optimistic confirmation, which writes a lock
   without a result, will change them again.
5. **What a node writes down is a shared type.** A rule that needs one more fact about the past, as S1 does, edits `Note`
   and with it everything.
6. **The slot steps at the paper level are given, not run.** A `Run` there is a record with rules, so that its rules can be
   met together is a separate question, which `Refinement/PaperExample` answers for G1 only.

## In a few sentences

A level says how a node reads votes, what binds its vote, and what it does with proposals. Proofs see each part only
through its contract. To add a feature, write the new part, its level, its obligations against the contract, and ten to
thirty lines of glue. Features of these three kinds fit without touching a file: E1 to E7 and D2 did. A feature that
breaks a contract, or needs a fact that nodes do not write down, means an edit of files that almost everything imports:
S1, S2 and D1 did. More detail is a step, proved once for all parts, and it carries safety, liveness and outages. The
weakest point is that finality with recovery is open. The chain, each part, the step from nodes, each keeper and
finality can be proved by different people from the start. The way to today's model is on one page in `map-steps.md`,
and its largest gap is the exact place of locks.