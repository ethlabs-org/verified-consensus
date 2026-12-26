# Optimistic confirmation at the paper level: the design

**It is a part of the voting chain, and the core does not change.** A node still votes once per slot and holds its locks as
before. An optimistic lock is a fast lock of its slot that binds a little earlier. So no new family is needed, and a reader
of any other level reads nothing new.

It is on by default today, so `Combined/Today` does not cover the runs of the default setup without it. The statements
compile and nothing is proved. They are in `ConsensusLeanTest/Layers/Optimistic`: the rule and its claims (`Rule`), today's
Goldilocks with it (`Level`), and what is to be proved (`Obligations`).

## Today's rule

In slot `s`, before 2 delays are over, a node looks at its votes of this slot after every message. It takes the highest
block that three quarters of the committee voted for and that is against no lock of the node. Who voted twice counts too.
It outputs the block and writes a fast lock on it. The count of slot `s` comes 4 delays later and runs as always.

## Where it fits: a lock that acts before it joins the others

Seen from the count of slot `s`, an optimistic lock is one more fast lock of slot `s`. The core already treats new locks as
today treats this one: the votes of slot `s` do not move it, and its expiry adds up over locks of earlier slots only. So it
can join the others at the count. Only what it does before that is new:

| When | What the optimistic lock of slot `s` does |
| --- | --- |
| count of slot `s - 1`, 2 delays into slot `s` | stops an output against it, and a new lock against it moves back |
| vote of slot `s` | binds it, if the lock was written before the node voted |
| vote and proposal of slot `s + 1` | binds them; the limits of finality move it, votes do not |
| count of slot `s` | stops outputs and other locks against it, then joins the locks, also if there is no result |

`Count.withQuick` adds these four things to the parts of any level, and `Quick.Rule` says when such locks are written.
They are data of the run with a rule, like votes and results.

**It costs other levels nothing.** No existing Lean file of the levels changes, and none of them has more to read. This level
adds 107 lines of code to the 584 of `Combined/Today`. `NoneIsToday` states that without optimistic locks the level is
`Combined/Today`, so nothing is restated.

**It needs today's head.** The simple head counts single votes only. With it the rule would be unsound: a node cannot know
yet who will vote twice, and later the block may have too few single votes left. In today's walk, who voted twice counts for
every block, so the block keeps its three quarters.

## What makes it sound

Let fewer than half of the committee be faulty.

1. **Two such blocks are on one chain, at any nodes** (`ThreeQuartersMeet`). Two sets of three quarters share at least half
   of the committee. So one of the validators in both is honest and voted once.
2. **All votes of the next slot go there** (`WalkPassesThem`). After one more delay every node has these votes, or two other
   votes of the same validator. So the block still has three quarters. More than a quarter are single votes, and a block
   against it has at most a quarter.
3. **No smaller share will do** (`ThreeQuartersTight`). With one vote fewer, two blocks against each other can both have it.

On a slot on time the condition holds by itself: voters outnumber the others, and all are members. In an outage it is the
condition that `Combined/Today` already has (`FewOthers`).

**Several optimistic locks in one slot** are on one chain and expire together. A node can lock a block and then a later one.
The lower lock adds nothing.

**An optimistic lock and one from the count** are never against each other, since the later one gives way. Their expiry
counts locks of earlier slots only, so a slot never adds its time twice.

**Votes need an order.** If many voters of a slot vote early, a node can write an optimistic lock before its own vote. Two
such votes must not rest on each other. Time rules this out, but the paper level has no time inside a slot for it. So
`Quick.Rule.order` says it.

## What is claimed

- **Safe** (`Quick.Safe`), if the slots stay good: all votes of later slots extend the block, every awake node confirms it
  from the next slot on, and it is on one chain with all that anybody outputs.
- **Fast** (`Quick.Live`): the block of a sole honest proposer is output 2 delays into its slot instead of 6. This needs a
  slot on time in which three quarters of the committee are honest and vote.
- **In keeping with what was confirmed before an outage** (`Quick.Survives`): no node outputs a block against it early.
- All claims of `Combined/Today` stay. If fewer than three quarters vote for a block, the chain is as fast as before.

**Not claimed: that the count of the same slot confirms the block.** It leaves out who voted twice, so it can stop below.
The next count confirms it. That is why today an optimistic output does not change the saved result.

## An example in which it matters

The committee has 8 members. 1 to 5 are honest, and 6 to 8 are faulty. In slot `s` a faulty proposer sends block `B` to 1, 2
and 3, and `B'` to 4 and 5, both on block `A`. The faulty members vote for both.

| When | `B` | `B'` | What happens |
| --- | --- | --- | --- |
| 2 delays into `s`, at node 1 | 1, 2, 3, 6, 7, 8 | nothing yet | 6 of 8 voted for `B`: node 1 outputs `B` and locks it |
| the same, at node 4 | 1, 2, 3 | 4, 5, 6, 7, 8 | 5 of 8 are too few |
| vote of slot `s + 1`, all nodes | 3 single, 3 twice: 6 | 2 single, 3 twice: 5 | all five vote for `B` |
| count of slot `s` | 3 single of 8 | 2 single of 8 | no majority: all counts give `A` only |
| count of slot `s + 1` | 5 single | none | all confirm `B` |

Node 1 outputs `B` 8 delays before any count does (`CountStopsBelow`).

**The lock matters one slot later** (`LockMatters`). In slot `s + 1` node 1 still has the six votes, so its walk goes to `B`
anyway. Now let the votes of slot `s + 1` be lost, and let node 1 get only those of 6, 7 and 8, for `B'`. Its count of slot
`s` gave a lock on `A` only, and from there the walk ends at `B'`. The optimistic lock keeps node 1 on `B`: three opponents
of eight are too few to give it up.

**With 4 faulty members of 8 it fails.** Two honest votes and four faulty ones are three quarters, for `B` and for `B'`.

## Compared with the claims text

- **A1.4 (a)**, the votes of the next slot extend the block, is the first part of `Quick.Safe`. Its premise about earlier
  votes of the same slot is `Quick.Rule.order` here. The other premises follow from a good slot.
- **A1.4 (b)**, the next result extends the block, is the second part. The text also says that the next fast test selects
  the block or a later one. The level does not claim this, since it needs half of the committee to be honest and awake.
- **OI**, optimistic inclusion, is `Quick.Live`.
- The planned equality of two optimistic confirmations of one slot is false, as the notes say. They are on one chain.

## What the proofs will need

The first two points change contracts that all levels share. Readers of claims do not see these, but proofs do.

1. **Locks that rest on no result.** `Resting` and `Steady` say that each lock rests on a result. They need a second case:
   three quarters of a slot voted for the block.
2. **Heads that reach a block without a majority of single votes.** `Reading.reaches` needs the same second case. A level
   with the simple head has no such blocks, so nothing changes there.
3. **Locks that not all votes of their own slot follow.** Up to a quarter of the honest votes of slot `s` can be against an
   optimistic lock of slot `s`. An honest validator can sign for finality with this lock at once, so a finalized block may
   have such votes against it too. `RootsFollowed` asks for more and has to be weakened. **This is the hardest point.**
4. **Locks that differ by node.** `HoldingWorks` is about one set of rules for all nodes.

Recovery gets a third reason why a block is firm. Three quarters are more than half, so nodes give up locks against it as
before.

## What the statements leave out

- Of all looks at the votes within a slot, only two are kept: just before the vote, and at the end of the time.
- Any node may write optimistic locks, also one that woke up just before. Today it must be joined. So the level has more
  runs, not fewer.
- When a node writes an optimistic lock, today it also stores where its limits move its other locks. Here it stores this only
  with its vote and with a count that has a result.
- A block that finality rules out is output early today, but not locked. Here the output is the locked block. The tip that
  today shows never goes beyond the head, so users see no difference in a good slot.
