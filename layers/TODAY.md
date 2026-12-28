# The step from today's engine

**The claims of today's Goldilocks on paper (`Combined/Today`) hold for every clean run of today's engine** (`engine_claims` in
`Check/TodayEngine`), with stock quorums. This text is about runs without optimistic confirmation. With it the claims hold
too (`engineClaims`, `layers/OPTIMISTIC.md`). Two steps give this, and both are proved:

1. **Nodes to paper**: `NodesRun` in `Combined/TodayCallsStep`. A run of nodes gives a run on paper. So the
   claims hold for nodes (`todayCalls_ok`). An example run meets all their premises (`TodayCalls.Two.occurs`).
2. **Engine to nodes**: `EngineRuns` in `Slots/TodayRunObligations`. A run of today's engine gives a run of nodes
   (`engineRuns`).

The claims speak of good slots and of what nodes confirm. A good slot of today's network is a good slot of this run
(`goodRead`), and `Slots/Map` says which of today's situations give good slots. What users see
is at any time at or below something that the node confirmed, and never less than its finalized block (`outputsRead`,
`output_root`).

## One call here is one call of a handler today

A node of `Combined/TodayCalls` changes its state with each call: a block, a vote, or a restart. At the end of each message
delay it acts, if it is awake. All arguments over slots stay in step 1, and step 2 compares calls one by one.

Today's proofs already list all handler calls of a run in their order (`simTraceAt`), and show that the engine makes exactly
these (`simTraceAt_goldilocksRun`). So the run of nodes is read off this list, not off the engine.

| Here | In today's run, with `D` the message delay |
| --- | --- |
| a block | its root. `a ≤ b` is ancestry among the blocks that honest nodes held, with genesis below all |
| step `T` | the block that the node proposed at `(T-1)·D`, then the calls before `T·D`, then the tick at `T·D` |
| a restart | in step `T` if it is after `(T-1)·D` and up to `T·D`: at the time of a tick it comes before the tick |
| a vote that the node casts | the first vote call after the call or tick that cast it |
| `known` | the blocks in the store, `F`, and `(h_j, J)` if `h_j > 0`. The greatest height is `h_max` |
| `votes s` | the entries of pool `s`, with the step instead of the time |
| `came` | the stamp of a block, for all times after the last restart |
| `since` | the step of `restartTime`, and 0 if there was none |
| `voted` | `votedSlot`, for slots after 0 |
| `locks` | today's locks. Slow locks agree in the blocks that they lock, since today writes only the highest |
| the keeper's `results` | `saved`, for the last `k` slots |
| `record`, `justified` | the chain state `σ` of the block in any honest store: `h`, `(h_F, F)`, `(h_j, J)`, the attestations |
| `proposal b` | slot, parent and listed votes of the block |
| not here | `latestConfirmed` (see `OutputsRead`), the attestation pool, the slashing record, `mayVote`, queues |

## Time and sleep

- Today a stamp counts if it is before a boundary. Here a call counts if its step is up to the boundary. This is the same,
  since the calls at the time of a tick come after it and belong to the next step.
- A node that votes early is read when it votes, also in the middle of a delay (`Run.voting`). A block that came right
  before its vote counts, and one right after does not. It may fall asleep afterwards. The paper level needs no change for
  this: `NodesRun` proves that `Chain/Run` works for it.
- A node that falls asleep keeps the calls that it had. After a tick that it missed, its next call is a restart. A restart
  within a delay is a call like any other, so it cannot stay hidden.
- After its compromise a node has no calls, as in the engine. After the end of the run no node is up.

## Finality is valid: `BlocksValid`

| Part of `Text.Valid` | Library |
| --- | --- |
| the order is a tree | `honestBlocksAt_coherent`, `anc_total` |
| one chain state for all stores | `σ_eq_honest_at` |
| heights grow, a height is left with two thirds | `chain_invariants`, `height_step`, `LeavesBy.rows` |
| a justified pair names a block of the chain and its height | `chain_invariants` |
| a final pair has two thirds of both kinds | `FinalizesBy.rows` |

## The pieces

| Piece | Says | Needs | Start from |
| --- | --- | --- | --- |
| A `BlocksValid` | names form a valid tree | nothing | the table above |
| B `StartAgrees`, `CallsAgree` | one call keeps two nodes in agreement | A | `CutStep`; `walkEnd_ghost`, `getConfirmation_eq_of_upper`, `live_locks_chain`, `sameExpiry` |
| C `Messages` | sleep, one vote per voter, no forged finality votes | A | `simTraceAt_att_unforgeable`, `held_att_signed`, `one_vote_per_slot_at`, `Slots/Map.Members` |
| D `ReadsAgree`, `EngineRuns` | nodes vote, propose and sign by the rules | A, B, C | `simTrace_cut_origin`, `released_vote_cast`, `createAtt_some`, `todaySigns` |
| E `GoodRead`, `OutputsRead` | which slots are good, what users see | D | `TodayCasts`, `World.Good.sent`, `TodayRooted`, `layers/OUTPUT.md` |

All are proved. B is the largest. It splits into the three parts of `Agree`: blocks and finality (`SameKnown`), votes and times
(`SameSeen`), locks and results (`SameLocks`).

## What stays out, as a condition on the run (`Clean`)

- Quorums are today's `⌈2n/3⌉`. Optimistic confirmation is off, or it is on and each committee has at least 2 members.
- The run follows the rules, no signature is forged, and no two observed headers have one digest.
- The honest validators of the finality rules are those never compromised in the run.
- The voters are read with a look-ahead of 4 delays or more. With a look-back it is 2 delays or more.

The statements cover deep sources, committees, signing calendars and held attestations.

## In the words of the certified statement

`EngineCorrect` puts the claims together with today's sleepy, healthy and outage conditions, and it is proved
(`engineCorrect`). `layers/CERTIFIED.md` compares it with the certified statement.
