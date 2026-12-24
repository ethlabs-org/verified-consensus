# The system-level definition

This page is for readers of the proofs. No certified statement reads what it describes, and nothing here is trusted. The
certified definition is in [`definition.md`](definition.md).

`CorrectProtocol` is an older definition of the same guarantees. It is stated for a *system*, an abstract space of runs,
and not for single runs of the execution model. The proofs for a fixed validator set prove its sleepy and healthy rows
and then carry them to single runs. Goldilocks proves them for a *chain shape*, a generic form of a slot-based protocol.
ePBS proves them directly. Comments call the problem L0, the execution model L1 and chain shapes L2.

Paths are under `ConsensusLean/`.

## From the rows to the certified statements

| Step | Goldilocks | ePBS |
|---|---|---|
| The node meets the obligations of a chain shape | `MeetsObligations`, proved by `meets_obligations` | none |
| The system-level rows follow | `ShapeObligations.correct` (`Main.lean`) | `sleepySafe_of`, `healthyLive_of` and the like (`Instances/EpbsGoldilocks/Proofs/Correct/`) |
| The compiled shape is the protocol of the headline | `correct_iff_compiled` (`Instances/Goldilocks/Lemmas/Obligations/Family.lean`) | none |
| The rows hold on single runs | `SleepyCorrect.of_system`, `HealthyCorrect.of_system`, `occurs_of_realizable` (`Lemmas/Model/OneRun.lean`; the outage fields of `Occurs` ask for more than the rows and are proved apart, `OutagesOccur`) | `sleepyRun_of_rows`, `HealthyCorrect.of_system`, `occurs_of_realizable_on` (same file) |
| The guarantees on every run | `goldilocks_always` | `epbs_always` |

The step to single runs needs leaders that name the committee the protocol declares (`Leaders.Observes`), which holds for
both protocols by definition. The guarantees on every run do not go through systems, because `CorrectProtocol` covers
only runs without a forged signature. It also says nothing about repeated or invented transactions. The proofs for a
changing validator set share the lemmas below these rows, not `CorrectProtocol` itself.

## The definition

`CorrectProtocol S X K` (`Milestones/CorrectProtocol.lean`) has three parts, for a system `S`, a progress reader `X` and a
contract `K` that holds only numbers and progress requirements.

- **`Behaviour`** is a fixed table of properties. Its rows `nested`, `finalMonotone`, `finalAccountable`, `nonFraming`,
  `sleepySafe`, `sleepyLive`, `persists`, `healthyLive` and `healedSafe` say what the guarantees of the same names in
  [`definition.md`](definition.md#what-a-correct-protocol-guarantees) say. A row holds on every valid run in its regime,
  unless the run's excuse holds. In the model, a run is valid if it follows the rules and has no forgery, and the excuse
  is an observed hash collision.
- **`Adequate`** rules out a system that is vacuous by construction. Every environment, every admissible selection and
  every GST have a valid run without an excuse, and every prefix of a valid run is a valid run. `sysOf_adequate` proves
  it once for all protocols.
- **`Realizable`** asks for sample runs in every regime. It is `Occurs` for a system.

`Milestones/System.lean` defines systems, their regimes (`System.Sleepy`, `System.Healthy`, `System.Outage`) and
`Progress`. A progress reader sees who is awake, honest and selected. It does not see the submitted transactions;
otherwise "every submission is `42`" would be a legal requirement (test `censoring_progress_rejected`).

A system need not be a real protocol: one whose reads come from an oracle can meet the definition. `sysOf`
(`Milestones/SysOf.lean`) closes that gap. It turns a protocol of the execution model into a system whose reads are
computed by honest code and whose log is the engine's own (`sysOf_log_faithful`, `Run.held_iff_served`).

**What follows for every `CorrectProtocol`** (`Lemmas/Problem/Facts/CorrectProtocol.lean`): with fewer than `α·n` faulty,
final reads agree in any network (`final_agree`), and in the healthy regime final is safe (`final_safe_healthy`). Two more
facts need no theorem of their own. If a regime holds only up to a time `b`, the guarantees apply to the run cut
short at `b`, which is a run with the same reads (`CutShort`). And after an outage, a final read is compatible with the
protected stable read: `persists` and `nested` make both prefixes of one read.

## Progress requirements

`Contract ProgressReq` allows two kinds of requirement (`Spec/Blocks/Progress.lean`). `Milestones/Progress.lean` and
`Milestones/Shape/ProgressFit.lean` add when a requirement is acceptable (`ProgressFits`, `ProgressTolerant`).

- `.recur ρ` is the leader pattern of the certified definition. It needs one leader per slot, chosen by the run. Some
  index must leave room for a bad slot in every window (`span + 2 ≤ gap`). "An honest ready leader in every slot" is
  rejected (test `recur_single_one_not_tolerant`).
- `.notReadyAtMost m` bounds how many validators are not ready at each time. Only the Tendermint example uses it, as a
  placeholder. The set may change over time, so the bound does not by itself give an honest ready round-robin leader
  within `m + 1` rounds: a schedule can let exactly the current leader sleep. A proof for such a protocol needs an
  argument about when leaders get their turn, or another requirement.

## Chain shapes

A `ChainShape` (`Milestones/Shape/Shape.lean`) describes a protocol by its slots, proposers, polls, committees and one
state machine. `compiled` turns it into a protocol of the model. `ShapeObligations F K`
(`Milestones/Shape/Obligations.lean`) collects what a protocol has to prove:

- `claims`: the rows of the table, stated about chains of blocks and not about ledgers;
- `admissible`, `serves`, `progressFits`, `progressTolerant`: checks of the numbers, of the outputs and of the progress
  requirements;
- `guardIdle`: honest code never signs a message that conflicts with one the node has seen itself sign. The engine does
  not prevent that, so this is what gives `nonFraming`.

`ShapeObligations.correct` turns them into `CorrectProtocol` for every finite set of validators. `ShapeObligationsAs p`
adds a label for the set of ledgers that a protocol provides (`Milestones/Profile.lean`): `ebbAndFlow` for all three,
`bft` for final only, `available` for available and stable. The label adds no claim. The Goldilocks endpoint is
`ShapeObligationsAs .ebbAndFlow`.

`Milestones/Review.lean` states five generic results of this kind, among them `ObligationsSufficient`, which has the type
of `ShapeObligations.correct`. `Solution.lean` proves them, and `ConsensusLeanTest/ReviewAxioms.lean` pins their types and
axioms. At constant faults, `ObligationsSufficientOn` is the statement for the static adversary.

**Examples.** `Examples/Shape/{Bft,Streamlet,Tendermint}.lean` hold contract numbers for three other protocols and prove
that the numbers are acceptable. They define no protocol and prove nothing about one.

## Canonical logs

Most sample runs use an *eager* log (`CommLog.EagerFrom g`): every honest message arrives at the next time after both its
sending and `g`, and none arrives before `g`. Such a log meets the network conditions only under conditions of its own:

- `EagerFrom.delivers`: any deadline function `dl` with `max a g < dl a` for all `a`;
- `EagerFrom.psync`: `PSync g'` for `g ≤ g'`, if `ΔAC > 1`;
- `EagerFrom.syncUntil`: synchrony up to any `b`, if `g ≤ 0`, `ΔAC > 1` and nothing is sent before time 0.

This is why the sample runs start at `ΔAC = 2`.
