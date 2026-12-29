# Optimistic confirmation at the paper level

**It is a part of the voting chain, and the core does not change.** A node still votes once per slot and holds its locks as
before. An optimistic lock is a fast lock of its slot that binds a little earlier. So no new family is needed, and a reader
of any other level reads nothing new.

It is on by default today, so `Combined/Today` does not cover the runs of the default setup without it. The texts are in
`layers/ConsensusLeanLayers/Optimistic`: the rule and its claims (`Rule`), today's Goldilocks with it (`Level`), and the
statements about counting and the examples (`Obligations`). **All of them are proved** (`Check/Quick*`), with no `sorry`.
Recovery after a disturbance (`Recovery`) and what users see (`Output`) are proved too. The model of nodes (`TodayCalls`)
has a switch for it (`Parts.early`), and `Nodes` gives the check and the lock keeper that go with it. `NodesLevel`
states what is claimed of nodes with the switch on, and what is assumed of their runs. The step from paper
(`NodesStep.QuickNodesRun`) is proved (`Check/NodesPaper`), and so are the claims for nodes (`optimisticNodes_ok`). A run
meets all assumptions while both nodes confirm a block early (`Check/NodesConfirm`). It ends before the count of that slot.
Nodes recover too (`NodesRecovery`), and what users see of them is proved at every moment between two calls
(`NodesOutput`). **The link to today's engine holds with the
switch on or off** (`engineRunsWith`, `goodReadWith`), and so do the claims for the engine (`engineClaims`).

## Today's rule

In slot `s`, before 2 delays are over, a node looks at its votes of this slot after every message. It takes the highest
block that three quarters of the committee voted for and that is against no lock of the node. Who voted twice counts too.
It outputs the block and writes a fast lock on it. The count of slot `s` comes 4 delays later and runs as always.

## Where it fits: a lock that acts before it joins the others

Seen from the count of slot `s`, an optimistic lock is one more fast lock of slot `s`. The core already treats new locks as
today treats this one: the votes of slot `s` do not move it, and its expiry adds up over locks of earlier slots only. So it
can join the others at the count. Only what it does before that is new.

**A write is a moment of its own.** Today a node checks after every message, so it writes at any time within the 2 delays,
often several times, and may sleep or restart right after. A run of the level lists these writes (`Write`), each with the
votes that the node had and with its limits then. All that a write does is read off there: the test, the last slot of the
new lock, the locks that stop it, and where the node stores all its locks. `Quick.stock` follows the locks of a node through
the slot: writes, vote, writes, count.

| When | What the optimistic lock of slot `s` does |
| --- | --- |
| when it is written | the node stores all its locks where its limits move them at this moment, for good |
| 1 delay into slot `s` | the node can sign for finality with it |
| count of slot `s - 1`, 2 delays into slot `s` | stops an output against it, and a new lock against it moves back |
| vote of slot `s` | binds it, if the lock was written before the node voted |
| vote and proposal of slot `s + 1` | binds them; the limits of finality move it, votes do not |
| count of slot `s` | stops outputs and other locks against it, then joins the locks, also if there is no result |

`Count.withQuick` and `Quick.locked` add this to the parts of any level with limits, and `Quick.Rule` says when a node
writes. The writes are data of the run with a rule, like votes and results.

**It costs other levels almost nothing.** The core does not change. Two texts of the levels with finality did: `Framed.Tied`
takes who holds a lock at which time, instead of the parts of the level, and `Framed.Guarantees` can take another outcome.
`NoneIsToday` states that without early confirmations the level is `Combined/Today`, so nothing is restated.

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

**Several optimistic locks in one slot** are on one chain. A node can lock a block and then a later one. The expiry of each
counts from the locks of earlier slots that are live at its write, so they do not add up. They need not expire together: if
the root passes an older fast lock between two writes, the second lock can end before the first.

**In ePBS a new lock is not moved when it is written** (`Fresh.moved`), whether it is optimistic or from the count. The
node moves all its other locks then, and the new one when it next stores its locks. A vote, a check and a count still move all
of them first. So the claims and their proofs are the same.

**An optimistic lock and one from the count** are never against each other, since the later one gives way. Their expiry
counts locks of earlier slots only, so a slot never adds its time twice.

**Votes need an order.** If many voters of a slot vote early, a node can write an optimistic lock before its own vote. Two
such votes must not rest on each other. Time rules this out, but the paper level has no time inside a slot for it. So
`Quick.Rule.order` says it, for the votes that a node had at its writes before its own vote.

## What is claimed

- **Safe** (`Quick.Safe`), if the slots stay good: all votes of later slots extend the block, every awake node confirms it
  from the next slot on, and it is on one chain with all that anybody outputs.
- **Fast** (`Quick.Live`): the block of a sole honest proposer is output 2 delays into its slot instead of 6. This needs a
  slot on time in which three quarters of the committee are honest and vote.
- **In keeping with what was confirmed before an outage** (`Quick.Survives`): no node outputs a block against it early.
- All claims of `Combined/Today` stay. If fewer than three quarters vote for a block, the chain is as fast as before.

**Not claimed: that the count of the same slot confirms the block.** It leaves out who voted twice, so it can stop below.
The next count confirms it. That is why today an optimistic output does not change the saved result.

**Recovery** (`Recovery`). Once the chain is renewed in slot `a`, all holds that `Today.Recovers` claims, and what
is shown early is safe. The lock that renews it can be an optimistic one of slot `a` itself, before any count found a block
above the old ones (`RenewedEarly`). Early output is fast from slot `a + 1` on.

**Finality keeps growing** (`Finality`), with the same numbers as in `Combined/TodayFinality`. A validator can sign for
finality with an optimistic lock, 1 delay into its slot at the earliest. All votes that a leader puts on the chain were signed
before he proposes. So the optimistic locks behind them are from slots that are over 2 delays by then. Three quarters of a
committee voted for each of these blocks, and the leader's block extends them. One thing more is asked of a validator that
must sign at or above a block: it could cross the block also each time when it confirmed another one early, since it then
stores all its locks anew.

**What users see** (`Output`). An early confirmation replaces the record of a node at once, so the block can be
seen 1 or 2 delays into its slot. Measured from the slot in which a block was confirmed, at a count or early, all claims of
`Combined/TodayOutput` stay as they are. Measured from the time when a reader saw it, two of them move, since it was seen
earlier (`Display.next`):

- Others see it from the count of the *next* slot on. Without early confirmations they see it as soon as they are asked in
  the next slot. In the example below, node 1 shows `B` 2 delays into slot `s`, and after the count of slot `s` nobody else
  does (`OthersLater`).
- A block seen during an outage is in keeping with what was confirmed before only up to votes of the last slot `e` of the
  outage. An early confirmation of slot `e + 1` can be against it, 1 delay into that slot. The run: the outage has full
  length, slot `e` is bad too, so all locks have expired, and the voters of slot `e + 1` slept before the outage.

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
the slot before. An honest validator votes to finalize a block only when a chain that it knows has justified it, with votes
from before (`Runs.finalizes`). So a
finalized block rests on votes that are older by one round. The heights that a node knows can already rest on the new lock at
this count. That does no harm: all votes of the slot extend what was fixed before, and one of these votes is behind the
lock.

**A writer may fall asleep or restart right after writing.** It passed on the votes that it had, so in a good slot they
reach the others. `Run.Good` does not say this, since it speaks of nodes that stay awake. So a slot is good at this level only
if it holds too (`Quick.Arrive`, `Quick.outcome`). The lock is kept, also through a restart.

**After a disturbance** the proof goes as for `Combined/Today` (`Check/QuickRecovery`): a block is *firm* if a lock on it could
be written, and all votes of good slots extend each firm block above the old heights. There is a third reason to be firm now,
three quarters of the committee. At its next vote a node gives up each lock against such a block, since those who back it are
more than half. Once the chain is renewed, a good slot is like one of a run from a good start (`Check/QuickSlot`, `Round`):
the roots of all nodes and the locks of those that are awake are followed, and the claims need no more.

**What users see** (`Check/QuickOutput`) rests on three facts. Every lock of a node is part of its record, write by write. A
part of the record stays as long as no root, no result and no early confirmation is against it. And the head extends all that
the reader confirmed early, since the reader still has the votes. The slot of the renewal needs one more: a node that
confirmed a block early there holds a lock on it at the count of the slot before, and this lock stops a result against it.

## What the statements leave out

- The level does not say that what a node knows grows from one write to the next, nor that a write takes the highest block
  that passes. So it has more runs, not fewer.
- Any node may write, also one that woke up just before. Today it must be joined. Only a node that is awake from the slot
  before until 2 delays into the slot *must* write.
- A node signs for finality at full delays, as today. A lock that is written between two of them can be used at the next.
- A node can sign 1 delay into the slot also with a lock that it writes later in the slot. These are more runs too.

## What users see of a node

`NodesOutput` says it for nodes, with the same definitions of the claims as on paper (`Chain/Output`), read at any moment
between two calls. Two things differ from paper:

- **A node shows what it confirmed early from the next call on** (`ShowsAtOnce`), also in the first 2 delays of the slot.
  There the head still comes from the votes of the slot before. But the node holds a lock on the block, and the walk starts
  from there.
- **The head is not a fixed walk.** It is any block that extends the root, each block with more than half of the votes, and
  each block with a live fast lock on it, as far as nothing that the node knows is against them (`Leads`). A block with
  three quarters of the votes need not have more than half of the *single* votes, if many voted twice. The lock covers this
  case.

The proof (`Check/NodesRead`, `NodesRecord`, `NodesShown`) uses that the record of a node 2 delays into each slot is the one
on paper, and that nothing which it confirms in between is against a block that was known before.

## The locks of a node

A node has one set of locks, each with the slot in which it was written. The paper level keeps them in three groups
(`Stock`), by whether their slot is before the last one, the last one, or not over. `Check/NodesLocks` shows that each move
of a node does the same to both, and `Check/NodesLocksRun` follows this through all calls of a run.

**Today's early check can lock genesis**, and the model keeps this. `optimisticSelect`
(`ConsensusLean/Instances/Goldilocks/Spec/AC/Confirmation.lean`, lines 96 to 101) takes the deepest block that three
quarters back and does not leave genesis out. This happens when three quarters have voted but agree on nothing above
genesis, and genesis is still the finalized block. The count does leave it out (`confirmationPath`, line 57). A lock on
genesis stops nothing, but `fastExpiry` (`Locks.lean` beside it, lines 41 to 43) adds `c` slots to the latest expiry of any
live fast lock of an earlier slot. So the next fast lock can bind longer than it would without it, by up to `c` slots less
the slots between the two, and never beyond `k` slots.

## The link to today's engine

`Slots/TodayRunSwitch` states the link with the switch as a parameter `on` (`EngineRunsWith`, `EngineClaims`,
`GoodReadWith`). It is proved for both settings by one proof, which splits only where the rules differ:

- **Locks** (`Slots/TodayRunLocks`, `TodayRunCount`, `TodayRunCheck`). Both nodes confirm the same block early (`pick_same`).
  At the count the rules read differently: a node here writes as if it had no lock of a running slot, and then moves each new
  lock back to where no lock is against it. Today's node looks for that block at once. Both find the same block.
- **Votes** (`TodayRunVote`, `TodayRunCalls`). Today's node takes its own vote within the call in which it votes. Here the vote
  is the next call (`own_vote`), and it can complete the three quarters.
- **A committee can have a single member**, as today's setup allows. Then the proposer's own vote is three quarters, and the
  node can lock its block and sign with the lock at the start of the slot. A larger committee cannot confirm that early. The
  paper level allows it as one more way to sign (`Quick.signs`, `own_lone` in `Check/NodesPaper`), and a run of nodes does it
  (`aloneOccurs` in `Check/NodesConfirm`). The link for ePBS allows it too (`Lone` in `Slots/EpbsLockSign`).
- **The other assumptions on nodes** (`TodayRunAssumed`). Votes are ordered by the cut at which they were cast, so nobody has
  its own vote before it casts it. A validator names a pair to finalize that is justified last on its chain, or pending
  there. Some block of its store has justified each such pair, and this block lies below the lock or the root for which the
  validator signs.
- **Good slots** (`TodayRunGood`). What a node has when it confirms a block early came in the first 2 delays of the slot, and it
  has passed this on, so it reaches the others by 3 delays (`Quick.Arrive`).

**What users see, and recovery**, hold with the switch on too (`Slots/TodayRunCorrect`). The proof differs from the one
without it in five places:

- **The record** (`TodayRunRecord`). Today's `latestConfirmed` is, at every cut between two calls, the record of the node
  here (`record_at`). A call and a count renew both alike.
- **Single reads** (`TodayRunShownEarly`). Today's head depends on the clock too, so it is not a function of the moment. The
  claims about nodes are therefore proved for one read and for two (`Check/NodesShown`), for any head that `Leads` allows.
- **Few others** (`TodayRunFew`, `Check/NodesTrim`). The level asks that the others are few in every slot, also in the slot
  that has begun when the run ends. There today's condition is used at the last moment of the run, for the others whose vote
  reaches somebody. The rest change no state.
- **Recovery** (`TodayRunRecoveryEarly`). Before a run is healthy nothing is known of committees. So the others need to be few
  only from slot `g` on (`NodesRecover`, `Optimistic.Recovers`). And the lock that renews the chain may be an optimistic one
  of a slot that has just begun, which costs 2 delays in the bound of `InTime`. The heal point stays the same.
- **The final ledger** (`engineFinalLive` in `TodayRunFinalProof`). Each early confirmation stores all locks where finality
  then moves them. So the lock of the last count is still there when a node signs, if the leader's block fits what the node
  knew at each of these moments (`new_lock` in `Check/NodesSign`). The latency is the same with the switch on or off.
