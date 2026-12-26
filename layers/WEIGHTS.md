# What must be true of the weights

`Combined/TodayWeights` is today's Goldilocks counted by weight: the chain by one weighting per slot, finality by the
weightings that belong to the block that is voted on. All its claims are proved. They rest on five conditions about
weights. This note says which claim fails without each, and where the draft specification does not meet it (EIP-8453,
branch `eip8453-catchup` at `4d562a9`).

Today's certified model does not weigh the votes of the chain: there every validator counts once. So nothing here
follows from the certified statements, and no run of today's engine tests it.

## Which claim fails without which condition

| Condition | Without it fails | In the draft specification |
| --- | --- | --- |
| All nodes count a slot with the same weights | safety, and with it all other claims about the chain | not ensured: a node that gets the first block of a dynasty late still counts by the one before. A check under the neighbours stands in, see below |
| The others weigh less than half of the committee, in every slot | the output may not survive an outage, and finality may leave it | depends on the draw; one heavy faulty validator can break it in a slot |
| No votes are enough for a block without an honest one | every claim about the chain: the faulty can then finalize what they like, and nodes follow | true with frozen weights; a long inactivity leak can break it on a branch that does not see the honest votes |
| Two branches that leave one height share a weighting (`Overlap`) | only accountability and the existence of a head | true with frozen weights, not with the inactivity discount |
| At each height the offenders weigh less than a third, in each weighting used there | the same two | an assumption, as today |

Without the last two, safety, progress, outages and the agreement of finality with the output still hold. `OverlapNeeded` is a
proved example for `Overlap`: nobody offends, and two conflicting blocks are final. The other rows are arguments by
hand.

**One set of weightings per block.** The level counts the votes to leave a height with a block and the votes to
finalize it by the same weightings. The specification counts by the pair of the last and the current dynasty, and the
block that justifies `T` can also enter the next dynasty (`process_height_events`). Then the votes to finalize `T` are
counted one dynasty later. So `sets T` cannot be the pair, only the dynasty that all counts for `T` share.

**Why branches share a dynasty, if weights are frozen** (by hand). Let the branches fork in dynasty `d`. The weights
of `d` and `d+1` are fixed by then. A branch enters `d+2` only after it has finalized a block of its dynasty `d+1`,
so a block after the fork. The other branch has left the height of this block with another one, or has not come so
far. That is a dispute at a lower height, and `Overlap` asks nothing after one. Without it both branches count by
`(d-1, d)` or `(d, d+1)`, and share `d`. For the certified dynasties the matching fact is proved (`HandsOver.shared`).

## If finality weights differ a little between branches

This is the case of the inactivity discount: the stake is frozen, the discount is not, and the specification calls
this open. Let the weight of any set of validators differ by at most `d` between two branches, and let `W` be the
total. Two quorums then share at least `W/3 - 5d/3`. (By hand, not proved in Lean.)

* **Accountability** holds with that smaller number in place of a third.
* **There is always a head** as long as the offenders weigh less than that number.
* **Safety, progress, outages and the agreement of finality with the output** do not change. They ask only for an honest vote in
  each quorum, on each branch by itself.

## If nodes count one slot with different weights

**The specification does not read the weights from the head of a node.** A node takes the highest dynasty of all
blocks that it holds, on any branch. (Today's mainnet takes the state of the justified checkpoint.) If it took its own
head, two nodes with the same blocks could still count differently, just when the chain is split, and a node could go
back and forth. For the claims only the distance counts: with nodes at most one step apart the next section applies,
with more even safety fails. Finality does not notice, since each chain counts its own votes.

### What the check of the neighbours gives

A node confirms a block, or writes a fast lock, only with enough votes under its own dynasty and under both
neighbours. If the next voter is at most one dynasty away:

* **What one node confirms is part of the head of every voter of the next slot**, if no earlier lock is against it,
  though each voter walks by its own dynasty only. The reason is that the voter's own dynasty is one of the three.
  Proved: `TodaySteps.StillHead`.
* From then on the nodes need not agree. All honest voters are above the block, so it is enough that they outweigh the
  others under each dynasty in use.

That nodes are at most one dynasty apart is an assumption in the specification, argued there under conditions on
finality. **Messages alone are enough**, together with the skip rule (`TodayWalks.CloseByMessages`, proved). A node
that counts a slot knew its dynasty at the start of the slot. One delay later the voters know it too, so they are at
most one behind. And what a voter knows when it votes, the node knows when it counts, so the voter is at most one
ahead. This needs that the first block of a dynasty reaches all awake nodes within one delay, also if its proposer
signed two blocks or if it is not above their finalized block (`TodayWalks.Spread` says why such a refusal does no
harm here). If it does not, a split of the votes can be won by one side at one node and by the other side at another.

### What it does not cover

* **Giving up locks** counts under the node's own dynasty only, and this is enough. A lock stays while all voters vote
  for it and the others weigh less than half of the committee under that dynasty. Proved: `TodaySteps.LocksStand`.
* **The head walk** counts under the node's own dynasty only. This is enough for safety, but it can cost a proposal. If
  the votes of a slot were split, a proposer and a voter one dynasty apart can stand on different blocks, and the voter
  does not vote for the proposal (`TodaySteps.SplitLasts`, proved). **This is no lasting stall.** A walk uses only the
  votes of the slot before. So once the proposer and the voters count one slot by the same dynasty, the next sole honest
  proposer gets its block confirmed in its slot, however long the split has lasted (`TodaySteps.SplitEnds`, proved for
  an example with any length).
  * Locks do not keep the split alive. In good slots nobody finds two conflicting blocks, so every lock lies below the
    votes of both sides. Validators sign for finality only below locks, so the limits of finality do not either.
  * In the specification nodes differ on a slot only if the first block of a dynasty comes after that dynasty has
    started. If it reaches everybody within one delay, that is one slot per switch, since no two slots are counted
    within one delay of each other. For this slot too there is a second walk: a voter that misses the proposal tries
    again with the dynasty that it had before the freeze. If only one new dynasty came up in between, one of its two
    walks counts as the proposer did. `Combined/TodayWalks` has this rule.
* **Slots that `has_stable_dynasty` skips.** The node confirms nothing in the slot and writes no lock, and the slow
  locks start their window again. So the claim that every awake node confirms again in each good slot leaves this
  node out for the slot. And if an outage starts before the window is full again, the locks that are left may expire too early to carry
  the output through it.

The skip does one more thing. It ensures that the dynasty by which the node voted just before is among the three that
it checks (`TodaySteps.OwnChecked`, proved from three properties of the specification that are read off by hand).
Without this a node could confirm a block against its own vote.

## What is proved and what is open

**Good slots in which dynasties spread in time give all claims** (`Combined/TodayMessages`, proved): safety, progress,
outages, and agreement of finality with the output. No condition about dynasties of nodes is left. A slot is good if
messages arrive within one delay, the voters outweigh the others by each dynasty in use, and the first block of a new
dynasty reaches all awake nodes within one delay. For progress one node must have counted the slot before the
proposal. An example covers a switch in the middle of a count (`TodayMessages.SwitchCovered`, proved): the step of a
slot grows between the count of the proposer and that of a voter, the second walk saves the proposal, and the voter
then skips the slot.

This puts together `Combined/TodaySteps`, where nodes can differ by one step, and `Combined/TodayWalks`, where a voter
can walk twice; their claims are proved too. `Combined/TodayWeights` has one weighting per slot at all nodes. How a
node learns its dynasty from blocks is read off the specification by hand (`TodaySteps.ByBlocks`). Recovery, the
output that users see, and optimistic confirmation have no version with weights.
