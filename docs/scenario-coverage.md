# Which situations have an example

A guarantee that starts with "if" says nothing when no run meets its conditions. This page says which situations are
shown to happen, by which theorem, and what each theorem leaves open. It is a reading map: no example here is a premise
of a certified statement, and no list of examples shows that a protocol is correct in other situations.

Files are under `ConsensusLeanTest/` unless they start with `ConsensusLean`. An example shows one of three things:

- **It happens:** a run, or a state of a node, meets the conditions, and something is at stake in it.
- **The bound matters:** without one condition the conclusion is false.
- **The definition is not empty:** a protocol that does nothing useful fails it.

The tests label their theorems (a), (b) and (c) as [`CONTRIBUTING.md`](../CONTRIBUTING.md) explains; (r) marks a theorem in
which something is rejected.

## Examples inside the certified statements

These need no trust in a test. `Challenge.lean` states them, for both protocols and for any five or more validators. For
Goldilocks, these runs and those of the outage and joining rows below exist only at a setup that has a set of timing
assumptions (`ContractAssumptions`).

| Situation | Stated in | What the runs show | What they leave open |
|---|---|---|---|
| Every regime, with one set of faulty validators throughout | [`Occurs`](../ConsensusLean/Spec/Occurs.lean): `sleepy`, `healthy`, `outage` | At every message delay above 1: a transaction is owed to a node that never received it directly, or a node was ready before the outage. The GST and the outage can be as late as wished. With the healthy guarantees, `healthy` gives a run in which an honest node reads a transaction as final (for ePBS, at a timeout that those guarantees allow) | What the faulty validators do is not stated. In `healthy`, messages arrive at once after the GST. In `outage`, no message need be late, and the protected read may be empty |
| Growing faults | `Occurs`: `sleepyGrowth`, `healthyGrowth`, `outageGrowth` | A validator is compromised less than one message delay after it alone received a transaction directly, and the transaction is still owed; or it is compromised after its stable read, which stays protected | Nothing says that it then attacks |
| Low participation | `Occurs`: `fewAwake` | At most `k` honest validators are awake at any time, for every `k ≥ 2` that is enough to outweigh one faulty validator, and transactions are owed | One faulty validator is enough for the statement |
| A changing validator set | [`ChangesOccur`](../ConsensusLean/Spec/Dynamic/Correct.lean) | A deposit and an exit are finalized and take effect; the sleepy and outage regimes occur on runs that use changed sets; a healthy run goes on although a third of all validators, exited ones included, are faulty (`beyond`). For ePBS this assumes a timeout of at least three times the FG slots | The owner of the request has weight before it. The row on joining below covers the other case. `beyond` shows a block accepted, not finalized; the row on leaving does |

## The examples that matter most

| Situation | Theorem | What it shows | What it leaves open |
|---|---|---|---|
| **An outage in which messages are late**, both protocols | `Outage/Goldilocks.lean`: `goldilocks_lateOutage`, `goldilocks_lateOutage_growth`; `Outage/Epbs.lean`: `epbs_lateOutage`, `epbs_lateOutage_growth` | The outage lasts as long as the protocol allows. Until it ends, no node sees anything that another validator signed and sent in it, and an honest message is late for an honest node that was awake throughout. One honest validator sleeps. A transaction was read as stable before the outage. With growing faults, its reader is compromised later. For `k ≥ 5` (`k` is the lock window in slots) a node misses a transaction that it reads on the same run without the outage | Transactions are not delayed, only messages between nodes. No competing block is shown. No message is lost for good: the network owes it again after the outage |
| **An outage with a conflicting block**, both protocols, five validators | `Outage/Rival/Goldilocks.lean`: `goldilocks_rivalOutage`; `Outage/Rival/Epbs.lean`: `epbs_rivalOutage` | A node reads a transaction as stable. During the outage it holds a new block, of a faulty leader, that conflicts with the block of that transaction, and an honest message is late for it. After recovery every ready node still reads the transaction | This last step applies the certified guarantee; it is not computed. Nobody is shown to vote for the block, and no read is shown to change in the outage. Nothing is final in the run |
| **Locks hold the votes in an outage**, Goldilocks. Proved for all runs, not shown as an example | `Outage/Locks/Run.lean`: `votes_keep_stable` | On every run in the outage regime, whatever the faulty validators send, a node that is honest and awake throughout votes in the outage only for blocks at or above the block of a transaction that a ready node read as stable at least `4k + 6` delays before it | A node that wakes up during the outage, a transaction first read as stable later than that, and ePBS. It is about votes, not reads |
| **A validator joins**, both protocols | `Valset/Joins.lean`: `goldilocks_joins`, `epbs_joins` | On a healthy run an honest node accepts a block decided by sets in which a validator has no weight, and later one decided by sets in which it has weight. It holds for every policy that hands over and settles, which both policies in the repository do (`policies`) | The validator had weight at genesis, as everybody does, and left first. Its weight is not shown to decide a block |
| **Validators leave**, both protocols, five validators or more | `Valset/Leaves.lean`: `goldilocks_leaves`, `epbs_leaves` | On a healthy run a third of the validators exit and then turn faulty. As late as one likes after that, a quorum signs a new block and an honest node finalizes it. All sets that decide it give weight zero to those who left and weight one to everybody else. It holds for every policy that hands over and settles | All exits are submitted at the start, and every message arrives at once. A validator that has left and goes offline counts as faulty. Nobody is shown to attack after leaving |
| A block becomes final in a run that is written out | `Goldilocks/Runs/OneValidator/Finalizes.lean`: `tickRun_finalizes` | A Goldilocks node finalizes block 2 or 3 at time 16, with parameters that the certified statement allows | One validator, no faults, no messages, and a run of the node, not of the network model |
| An ePBS run of several slots with builders | `ConsensusLeanWitness/EpbsGoldilocks/Healthy/`: `g3_bundle` (`G3b.lean`), `g5b_next_bundle` (`G5b.lean`), `g4b_hl_beacon` and `g4b_hl_full` (`HL13.lean`) | Two validators; one proposes on the bid of the other. The builder pays, the next proposer builds on the payload, and every node reads the block, then its payload, as confirmed | Nobody is faulty or asleep, and every message arrives at once. **CI does not build this library**, because it needs more memory; it is built before a change to it lands ([`checks.md`](checks.md)) |

## Where a bound matters

These theorems break one condition and show what goes wrong. "Run" means a run of the network model or of the node;
"rule" means that one function of the protocol is evaluated on numbers or on a state that no run is shown to reach.

| Condition | Theorem | Kind |
|---|---|---|
| Fewer than a third of all validators are faulty: else two honest nodes finalize conflicting blocks | `Goldilocks/Run/Conflict.lean`: `finalizedSafe_needs_fault_bound` (six validators, four faulty) | run of the node |
| A conflict need not convict more than `2q − n` of `n` validators, where `q` is two thirds of `n`, rounded up. That is about a third for large `n`, but 2 of 4 | `Goldilocks/FG/AccountableTightness.lean`: `conflicting_finalizations`, `slashable_card_le` | rule, for every number of validators |
| A proposer stays honest for one delay after it proposed: else a compromise right after it breaks sleepy liveness | `Goldilocks/Regimes/ProposerHold.lean`: `sleepyLive_hold_zero_false` | run of the network model, with fixed parameters. It refutes the older, block-based guarantee, not the certified one |
| An outage lasts at most `4k − 5` delays: at `4k − 4` a bound that the proof uses fails | `Goldilocks/Regimes/BudgetTightness.lean`: `budget_four_k_minus_four_breaks` | arithmetic, for `k = 2` and one start time. It does not show that the protocol fails |
| A waking node waits for the catch-up before it counts as ready | `Goldilocks/Compose/Restart.lean`: `restart_at_one`, `readyImpliesJoined_needs_catchUp` | run of the network model with a real restart |
| Nodes forward a block with its ancestors: else a node stays stuck after the GST | `Goldilocks/FGStore/BareForwarding.lean`: `bare_forwarding_stuck`; control: `ancestor_forwarding_accepts` | block store fed by a delivery schedule |
| A compromised key can fill the vote limit before an honest vote arrives | `Goldilocks/AC/PoolCapRejection.lean`: `third_vote_rejected` | rule |
| ePBS: at 41 of 100 votes a builder does not release. With 59 votes in time and 21 more disclosed late it does not release and is still charged | `EpbsGoldilocks/ReleaseRejection.lean`: `no_release_41_59`; `EpbsGoldilocks/SettlementRejection.lean`: `late_disclosure_exceeds_fifth` | rule |
| ePBS: a lock from before the GST can keep a node from confirming an honest block | `EpbsGoldilocks/G4bRejection/Beacon.lean`: `lock_written`, `read_vetoes_b`; the same for a payload in `Full.lean` | rule. Whether a full run gets there is open |
| ePBS: a block on a full parent comes with the parent's payload envelope | `EpbsGoldilocks/PayloadDependency.lean`: `full_child_without_envelope_refused`, `contents_first_admits_full_child` | rule |

## Do the definitions exclude anything?

- **Regimes and network.** `Problem/Regimes.lean` and `Problem/Network.lean` have small schedules on both sides of each
  condition: a lost message (`psync_lost_message`), an outage with a late one (`outage_async_log`), a sleeper that the
  sleepy regime allows and the healthy one does not (`sleepy_with_sleeper`), a receipt one time unit too late
  (`receipt_at_deadline`). `Problem/Growth.lean` does this for growing faults. These are not runs of a protocol.
- **Requests.** `Valset/Members.lean` computes the weights after deposits, exits and repeated requests by hand.
- **Useless protocols.** For a fixed validator set, the certified definition rejects a protocol with an output that is
  always empty, which cannot meet both `HealthyCorrect` and `Occurs` (`Problem/Useless.lean`: `silent_rejected`), and
  one that outputs from the start a transaction that nobody submitted (`inventor_rejected`). `Shape/Leaks.lean` and `Problem/CorrectProtocol.lean` reject more kinds, such as a system
  without a valid run (`empty_valid_not_correct`), by the [older definition](system-level-definition.md) only.
- **Changing sets.** `Valset/Mechanisms.lean` rejects a policy that never changes the set (`frozen_rejected`) and one
  that takes a request back (`backward_rejected`), also by an older statement
  (`ConsensusLean/Instances/Goldilocks/Milestones/TableRule/Statement.lean`).

## Examples for the lemmas

A reader of the proofs finds beside most lemma files a test that meets their conditions together. `Goldilocks/FG`,
`FGStore` and `Frame` do this for finality, `Goldilocks/AC` for the available chain, `Goldilocks/Compose`, `Run`,
`Regimes` and `Healing` for whole nodes, and `EpbsGoldilocks/MultiNode` for two ePBS nodes with an outside builder. Many
use one validator and no faults: they show that the conditions fit together, not that they hold under attack.
`Goldilocks/Run/Faulty.lean` (`faulty_run`) has one faulty validator among four, and it is silent.

## Situations without an example

None was found for these:

- A healthy run in which messages between nodes take nearly the whole delay, or a node wakes at the GST and has to catch
  up.
- An outage in which somebody votes for the conflicting block, a node wakes up, or a transaction itself is late.
- A run with growing faults in which the compromised validator attacks and the certified guarantees hold.
- An ePBS run in which a faulty builder keeps its payload back, in the network model and with a regime that holds.
- A validator that joins and whose weight a quorum needs.

When you add an example, say which conditions it meets, what is at stake in it, and what it leaves open. A row describes
the theorem, not the run that its proof builds.
