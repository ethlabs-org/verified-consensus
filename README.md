# verified-consensus

Machine-checked proofs, in [Lean 4](https://lean-lang.org), that two consensus protocols are correct under stated network and adversary assumptions:

- **Goldilocks** combines an *available chain*, which keeps growing while many validators are offline, with a *finality gadget*, which finalizes blocks when the network is healthy ([specification](specs/goldilocks/tex/)).
- **ePBS Goldilocks** keeps that finality gadget and changes the available chain so that a block only commits to its payload, which a builder publishes separately ([specification](specs/epbs-goldilocks/tex/)).

## What is certified

[`Challenge.lean`](Challenge.lean) lists seven statements. The full checks verify that [`Solution.lean`](Solution.lean) proves exactly these, from Lean's three standard axioms.

| Statement | Goldilocks | ePBS Goldilocks |
|---|---|---|
| The protocol is correct, with a fixed validator set | [`GoldilocksCorrect`](ConsensusLean/Instances/Goldilocks/Statements/Correct.lean) | [`EpbsCorrect`](ConsensusLean/Instances/EpbsGoldilocks/Statements/Correct.lean) |
| The assumptions of that statement can be met; for Goldilocks, those of the healthy guarantees at every setup with a set of timing assumptions | `GoldilocksRegimesOccur` (same file) | `EpbsRegimesOccur` (same file) |
| The protocol is correct while its validator set changes | [`GoldilocksDynamicCorrect`](ConsensusLean/Instances/Goldilocks/DynastyRule/Dynamic.lean) | [`EpbsDynamicCorrect`](ConsensusLean/Instances/EpbsGoldilocks/DynastyCorrect.lean) |

The seventh, `CutShort` ([`Spec/Correct.lean`](ConsensusLean/Spec/Correct.lean)), holds for every protocol: a run cut short is a run with the same reads. So if a signature is forged late in a run, the guarantees still apply to the part before it, wherever their assumptions hold in that part.

The library proves more than this. Whatever is not in `Challenge.lean` is "proved, not certified": no reader of the seven statements needs it. For ePBS, transactions and requests to join or leave reach the chain only in payloads, so certified liveness assumes that good slots recur (`GoodSlotsOn`): a builder that includes what is available, a payload that is out in time, an honest proposer and a payload committee with an honest majority. No safety guarantee assumes anything about builders.

## Read it in this order

1. [`docs/definition.md`](docs/definition.md) says in prose what "correct" means, and gives the numbers of both protocols.
2. [`Challenge.lean`](Challenge.lean) is the list of certified statements.
3. [`Spec/Correct.lean`](ConsensusLean/Spec/Correct.lean) states the guarantees and their assumptions in Lean, and [`Spec/Occurs.lean`](ConsensusLean/Spec/Occurs.lean) that the assumptions can be met. Neither names a protocol.
4. For the protocol you care about, read its `Statements/Correct.lean`, linked in the table, and then its rules in `Spec/`.
5. [`docs/definition.md`](docs/definition.md#reading-order-the-trusted-files) lists every file that the statements rely on, in order. [`TRUST.md`](TRUST.md) says what you must trust and what each check guarantees.

If you care only about a fixed validator set, skip `Spec/Dynamic` and the two `…DynamicCorrect` statements. Nothing else reads them. You can skip `Lemmas/`, `Proofs/`, `Milestones/` and the whole of `layers/` in any case: they hold the proofs, and Lean checks those.

## What the guarantees assume

There are *n* validators, each with one key. Transactions are submitted to them, and each honest validator *reads* a **confirmed** ledger from the available chain and a **finalized** ledger from the finality gadget. The adversary knows everything, controls the faulty validators, and can compromise more of them during a run, at once and for good. Honest validators can fall asleep and wake up. A validator is *ready* when it has been awake for the last 12 message delays (`ΔAC`).

| Regime | Network | Participation |
|---|---|---|
| any | anything | anything |
| sleepy | synchronous throughout | at every time, the ready validators that are still honest 5 delays later outnumber those faulty by then, among all validators and in the slot's voting committee |
| outage | synchronous except for one bounded period | the same over a longer look-back: whoever was awake in it and is not ready counts against the majority |
| healthy | synchronous from some time on (the GST), and separately sent finality votes arrive within a fixed number of delays | from the GST on, every honest validator is awake; fewer than a third of all validators and fewer than half of each voting committee are ever faulty |

Under these conditions, both protocols guarantee:

- **Always:** the finalized ledger never rolls back and is a prefix of the confirmed one. No ledger repeats a transaction, and none contains one that was neither submitted, nor relayed by the network, nor in a faulty validator's message. If two honest validators read conflicting finalized ledgers, what they saw convicts at least a third of the validators. An honest validator is never convicted.
- **Sleepy:** ready validators read confirmed ledgers that agree and only grow, and a submitted transaction is in all of them within a bounded time.
- **Outage:** what a ready validator had confirmed well before the outage is still in the confirmed ledger of every ready validator from 9 delays after it ends. During the outage only the always guarantees hold: nothing more is promised about the confirmed ledger until those 9 delays have passed.
- **Healthy:** from a bounded healing time after the GST, the confirmed ledger is safe again, whatever happened before, and transactions reach both ledgers within a bounded time.

Liveness, and safety after healing, also need honest ready proposers often enough: one in every window of `X` slots, and for finality four at a fixed spacing. The finality gadget's timeout must be at least twice that spacing and at least 6 slots in Goldilocks, and three times that spacing in ePBS. Only the healthy guarantees need this. [`docs/definition.md`](docs/definition.md#the-numbers-of-the-two-protocols) gives all numbers.

**Cryptography can fail in the model.** Each guarantee names the failure that lifts it, a forged signature or a hash collision. Three hold regardless: finality never rolls back, the ledgers nest, and no transaction repeats. One check is assumed to be exact: a node discards every message signed by a validator that was not selected for the role it signs in.

**When the validator set changes**, faults and convictions of the finality gadget are counted by stake, in the validator sets that decide each block. The available chain still counts validators. When the network is healthy, every finalized deposit or exit takes effect by a public deadline.

[Not modelled](docs/definition.md#scope): forward-secure keys, recovery from compromise, weighted votes in the available chain, limits on message size, transaction validity, fees and capacity.

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get                       # Mathlib's prebuilt files
lake build && lake test                  # the library, the tests, and the pins of statements and axioms
lake build Solution                      # the certified theorems, with the layered model that proves them
RUN_DIR="$(mktemp -d)" scripts/check.sh --fast   # the trust checks; --full adds kernel replay and the comparator
```

CI runs the fast checks on every pull request and push to `main`, and the full checks nightly ([`docs/checks.md`](docs/checks.md)).

## Repository map

```text
Challenge.lean, Solution.lean, comparator.json   the certified statements, their proofs, and how the two are compared
ConsensusLean/Spec/                              what a run is and what a correct protocol guarantees
ConsensusLean/Instances/{Goldilocks,EpbsGoldilocks}/   each protocol: rules (Spec/), statements, proofs
ConsensusLean/ (the rest)                        proofs that no protocol owns, and what they are written in
ConsensusLeanTest/, ConsensusLeanWitness/        tests, example runs, the pins of statements and axioms
specs/                                           the protocol texts (LaTeX)
layers/                                          shorter versions of the protocols; the certified theorems are proved from them
scripts/                                         the checks
```

- [`docs/layout.md`](docs/layout.md): the folders in detail, and where a new file goes.
- [`docs/goldilocks-mapping.md`](docs/goldilocks-mapping.md) and [`docs/epbs-goldilocks-mapping.md`](docs/epbs-goldilocks-mapping.md): from each claim of the protocol texts to its Lean statement.
- [`docs/roadmap.md`](docs/roadmap.md): the main results, certified or not, and their status.
- **To work on the proofs,** start with [`layers/DESIGN.md`](layers/DESIGN.md), which explains how the two parts fit together, and [`docs/layout.md`](docs/layout.md).
- [`docs/change-a-rule.md`](docs/change-a-rule.md) and [`docs/new-protocol.md`](docs/new-protocol.md): how to change a protocol, or add one. [`CONTRIBUTING.md`](CONTRIBUTING.md) has the conventions.
- [`layers/DESIGN.md`](layers/DESIGN.md): the layered model, which starts from a short protocol without messages. The certified theorems are proved from it.
- [`docs/decisions.md`](docs/decisions.md): why the model and the repository are the way they are.

Licence: Apache-2.0 ([`LICENSE`](LICENSE)).
