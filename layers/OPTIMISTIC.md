# Optimistic confirmation at the paper level

**It is a part of the voting chain, and the core does not change.** A node still votes once per slot and holds its locks as
before. An optimistic lock is a fast lock of its slot that binds a little earlier. So no new family is needed, and a reader
of any other level reads nothing new.

It is on by default today, so `Combined/Today` does not cover the runs of the default setup without it. The texts are in
`ConsensusLeanTest/Layers/Optimistic`: the rule and its claims (`Rule`), today's Goldilocks with it (`Level`), and the
statements about counting and the examples (`Obligations`). **All of them are proved** (`Check/Quick*`), with no `sorry`.
Recovery after a disturbance is not claimed for this level. The model of nodes (`TodayCalls`) and the link to today's
engine have optimistic confirmation switched off.

**The level does not cover all runs of today yet.** It looks at a node 1 and 2 delays into the slot, and today a node writes
these locks at any moment in between. So it leaves out a node that writes a lock and restarts in the same slot, limits that
change between two writes, and an expiry that depends on them. The rule will read the moment of each write.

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
| when it is written | the node stores all its locks where its limits move them |
| 1 delay into slot `s` | the node can sign for finality with it |
| count of slot `s - 1`, 2 delays into slot `s` | stops an output against it, and a new lock against it moves back |
| vote of slot `s` | binds it, if the lock was written before the node voted |
| vote and proposal of slot `s + 1` | binds them; the limits of finality move it, votes do not |
| count of slot `s` | stops outputs and other locks against it, then joins the locks, also if there is no result |

`Count.withQuick` and `Quick.locked` add this to the parts of any level, and `Quick.Rule` says when such locks are written.
They are data of the run with a rule, like votes and results.

**It costs other levels almost nothing.** The core does not change. One text of the levels with finality did: `Framed.Tied`
now takes who holds a lock at which time, instead of the parts of the level. This level adds 129 lines of code. `NoneIsToday` states that without optimistic locks the level is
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

On a slot on time the condition holds by itself: voters outnumber the others, and all are members. The claims ask for it in
every slot (`FewOthers`), as today's committee conditions do. It matters in the slot after the last good one. There a voter
can write an optimistic lock just before it votes. If the faulty members had three quarters of the committee, they alone
could move it off the chain.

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

## How the proof goes

A block is *fixed* in a slot if a result of the slot extends it, or an optimistic lock of it does. In a good run all later
votes extend it (`Check/QuickChain`, `follow`). Two things are harder than without optimistic locks.

**Not all votes of its own slot follow an optimistic lock.** Up to a quarter of the committee can be honest voters that voted
against it. In `Combined/Today` all votes of a slot extend every root that a node has until the count. Here a root can rest
on an optimistic lock of the same slot. So the proof uses less: for each root, all votes of the slot extend it, or three
quarters of the committee backed it in this slot (`Carried`). Two such blocks are on one chain, and that is enough.

**Finality can use the lock at once.** If many vote early, a node can write the lock and sign for finality with it 1 delay
into the slot, when others are still to vote, maybe against it. No finalized block can rest on this vote before the count of
the slot before. An honest validator votes to finalize a block only when a chain has justified it (`Runs.finalizes`). So a
finalized block rests on votes that are older by one round. The heights that a node knows can already rest on the new lock at
this count. That does no harm: all votes of the slot extend what was fixed before, and one of these votes is behind the
lock.

**A writer may fall asleep right after writing.** It passed on the votes that it had, so in a good slot they reach the others
(`Runs.reaches`). Its lock is kept.

## What the statements leave out

- Of all looks at the votes within a slot, only two are kept: just before the vote, and at the end of the time.
- Any node may write optimistic locks, also one that woke up just before. Today it must be joined. So the level has more
  runs, not fewer. Only a node that is awake from the slot before until 2 delays into the slot *must* write one.
- **A difference in time**: when a node writes an optimistic lock, today it stores its other locks where its limits of that
  moment move them. Here it uses its limits 1 delay into the slot, when it votes, and then those 2 delays into it, at the
  count. The limits can change only within these two delays.
- A node signs for finality at full delays, as today. A lock that is written between two of them can be used at the next.
- A block that finality rules out is output early today, but not locked. Here the output is the locked block. The tip that
  today shows never goes beyond the head, so users see no difference in a good slot.

## What the link to today's engine will have to show

- `Runs.reaches`. `Slots/World.Good.sent` gives it for all that an honest node has sent within the first 2 delays.
- `Runs.finalizes`. Today's `finalityPair` names the last justified block or a pending one, both justified on the chain that
  the validator signs for.
