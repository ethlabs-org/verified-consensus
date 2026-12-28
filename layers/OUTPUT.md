# What a node shows to its users

`Confirms` says what a node finds when it counts a slot. Today's certified statement is about something else: what a node
shows when somebody asks, at any time (`acConfirmed`). This is the common part of two blocks:

* its **record**, the block that it stored when it last confirmed something new. It survives sleep and restarts. If it is
  not in the node's tree, the node's finalized block (its root) takes its place;
* its **head**, for which it would vote now.

`Chain/Output` defines this for any level and states the claims. `Chain/OutputGlue` proves them from the claims about the
chain and from named facts. `Combined/TodayOutput` does it for today's Goldilocks on paper.

## The output depends on the next slot

Right after the count of slot `s`, the head already comes from the votes of slot `s + 1`. So what a node shows then needs
slot `s + 1` to be good too, and `Confirms` needs only the slots up to `s`.

**The output can be less than what `Confirms` promises** in two cases. Both agree with today's certified statement.

1. **The votes of the next slot are missing** (`ShowsLess`). The head then falls back to the highest lock of the node, or to
   its root. A block that was confirmed just now may have no lock yet, if fewer than half of the committee voted. The node
   does not show it, or takes it back. Today's statement promises nothing from the start of an outage until it has
   recovered.
2. **An old record is on a branch that the chain has left** (`OldRecordShows`). As long as the results are only a part of
   this record, the node keeps it. When its head goes to the old branch for a moment, the node shows a block that no count
   confirmed since, and then takes it back. So after a disturbance the output is safe only once all nodes have confirmed a
   *new* block (`Outcome.Fresh`), for example that of a sole honest proposer. Today's statement asks for such proposers
   before its heal point.

**Today's Goldilocks needs a new block too** (`OutputRecovers`). Once the chain is renewed, the output has all that is
confirmed, and is live. It is safe from the first new block on, for example that of the first sole honest proposer. The
block that renews the chain does not do for this. By hand: before the renewal a node can have found a block `E` above it,
with more than half of the votes that arrived, but less than half of the committee. No lock then keeps the others on `E`.
They can settle on another block, while results only repeat what lies below `E`, so the node keeps `E` as its record. When a
validator that voted twice lifts `E` for a moment, the node shows it, and takes it back. `Confirms` has no such gap.

**With optimistic confirmation** a block can be in the record before any count. `Optimistic/Output` states the claims for
this level, and `OPTIMISTIC.md` says which two of them move.

## The awkward cases

| Case | What happens |
| --- | --- |
| A record from before a disturbance is against the head | the node shows only what both share, until it confirms a new block |
| A node has just woken up | it is a reader once it was awake through a whole slot and its count; that count updates its record |
| Between the vote and the count | nothing special: the head comes from the votes of the same slot all the time |
| A lock stops a result | the record stays, and it has all that `Confirms` claims: every lock is part of the record |
| The root moves past the record | the root takes its place; everybody voted for it |

## The head at any time

The head is the end of today's walk over all votes that the node has now, from its live locks. Two things differ from the
walk of a voter.

* **The last count can leave locks behind** that bind no vote any more, but are live until the slot is over. The head still
  starts from them (`beforeCount`).
* **A last step to a block of the current slot** needs no votes. The paper level does not know the slot of a block, so it
  allows a step to any block right above the end of the walk. Such a head shows no more than the record allows. Without
  optimistic confirmation no record has a block of the current slot. With it a record can, and then the step matters.

## What is proved

All of it, with no `sorry`: the output is safe from a good start, has all that was confirmed, is live, and survives an
outage (`output_claims` with `outputFacts`), it recovers as above (`outputRecovers`), and there is a head at every time
(`outputThere`). Both examples are proved (`showsLess`, `oldRecordShows`). What is finalized at a node is always shown.

Two facts hold in every run, whatever the network does. They were not stated before:

* **Every lock is on a block that its node confirmed**, and is part of its record. The reason is that a node writes no lock
  against one that it still holds, not even against one that binds no later vote.
* So **the finalized block of a node was confirmed by some node before**, if more than a third of the validators are honest.

A reader has to be awake when it is asked, and to have counted the slot before.
