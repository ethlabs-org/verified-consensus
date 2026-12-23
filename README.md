# verified-consensus

A machine-checked proof, in [Lean 4](https://lean-lang.org), that **Goldilocks** is a correct consensus protocol under stated network and adversary assumptions. Goldilocks combines an *available chain* that keeps growing while many validators are offline with a *finality gadget* that finalizes blocks when the network is healthy; its specification is in [`specs/goldilocks/tex/`](specs/goldilocks/tex/).

**The adversary grows.** The model, the generic statements and the Goldilocks claims cover an adversary whose set of compromised validators grows over the run; a constant set is the static adversary.

The proved headline theorem is `goldilocksCorrect`. It says that Goldilocks is a correct protocol with the ordinary two-thirds quorum, for every finite set of validators and every choice of its other parameters (the lock window `k ≥ 2`, the timeout `δt` and the rest) that meets its timing assumptions.

In the default setup, every validator may sign a finality-gadget attestation at every protocol step (each multiple of the network delay `ΔAC`) and releases it at once, and the optional deep finality sources are off. The timing assumptions are then that `fgSlots`, which bounds the gadget's attestation delay in a healthy network (see the healthy regime below), is at least 2, and that the timeout is at least `3·fgSlots` slots. In general, a validator may wait up to `G` more steps for a chance to sign, and then up to `R·ΔAC` for a chance to release. The timeout must then be at least `3·finalSlots` slots, where `finalSlots = ⌈(4·fgSlots + R + G)/4⌉`. If deep finality sources are on, their depth must also be large enough. (In Lean: `ContractAssumptions` and `finalSlots` in [`Obligations.lean`](ConsensusLean/Instances/Goldilocks/Statements/Obligations.lean).)

The guarantees come with explicit timing bounds, as formulas in these parameters and in how often honest proposers appear (the window length `X` below). The proof composes two parts. The first is generic: a precise definition of a correct consensus protocol, and a theorem that any protocol written in a standard blockchain form and meeting a list of conditions on a class of runs satisfies it on that class. The second shows that Goldilocks meets those conditions.

The headline also states `Params.OptimalFaultTolerance`: Goldilocks uses `θ = ½`, `β = ⅓` and `βK = ½`.
Generic correctness admits non-optimal fractions; its realizability population and awake-count requirements
follow those fractions. Optimality is a conjunct of the Goldilocks headline, not a premise of correctness.

## What "correct" means

**The setting.** There are *n* validators, each with one signing key. Some are *faulty*: the adversary controls them completely and knows everything, but cannot forge honest signatures. The set of faulty validators can grow during a run. A compromise is immediate and permanent, and from then on the adversary holds the validator's ordinary key. It can sign anything with that key, including objects that claim an earlier slot, while what the validator did while honest stays honest. A constant set is the static adversary. Honest validators can be *asleep* (offline) and wake up later. Clients submit transactions to awake honest validators. Each honest validator *reads* chains from its local view; Goldilocks gives two reads: the **confirmed** chain (from the available chain) and the **finalized** chain (from the finality gadget).

**The network.** Time is discrete. A message an honest validator sends at time *t* reaches every honest validator that stays awake within the delay bound `ΔAC`, and so do transactions. The exception is finality-gadget attestations sent on their own, or in a relay that carries only attestations: only the healthy regime promises that they arrive, within (4·`fgSlots` − 6)·`ΔAC` after both their sending and the GST. Before the *global stabilization time* (GST) the network can be asynchronous; afterwards the bounds hold. A validator that wakes up is sent again what it missed, within the same bound.

**The regimes.** Each guarantee holds in a stated set of conditions, called a regime:

| Regime | Network | Participation |
|---|---|---|
| sleepy | synchronous from the start | at every time `t`, *ready* validators still honest at `min (t + ahead·ΔAC) horizon` outnumber the validators compromised by then, in the population and in every nonempty selected committee (no look-back) (Goldilocks proof target: `ahead = 5`); under constant faults, the faulty ones (a validator is ready after a short awake catch-up period) |
| healthy | synchronous after a GST, and finality-gadget attestations arrive within (4·`fgSlots` − 6)·`ΔAC` | fewer than *n*/3 faulty, and fewer than half of each committee selected after the GST, charged at the horizon; every honest validator awake after the GST |
| outage | one bounded period of asynchrony | at every run time, η-sleepy participation (θ = ½) in the population and every nonempty committee selected in the look-back: validators ready with catch-up `max (19ΔAC) (η·ΔAC − 1)` outnumber faulty validators plus the other honest validators awake anywhere in the look-back, with faults charged at `min (t + 5ΔAC) horizon`; Goldilocks sets `η = 12k + 7`, and selection times are clamped at zero. Validators may fall asleep; readers retain catch-up `19ΔAC` |

**The guarantees.** For Goldilocks, certified against a growing adversary (faults that only grow over a run), which includes constant faults.

- **Always, in any network:** honest validators are never convicted by the evidence honest nodes see; the finalized chain never rolls back and is a prefix of the confirmed chain; and if two honest validators ever read conflicting finalized chains, the evidence in their views convicts at least *n*/3 validators (*accountable safety*).
- **Sleepy regime:** the confirmed chain is *safe* (ready honest readers agree; the chains they read are prefixes of one another) and *live* (every transaction submitted to an awake honest validator appears in every ready reader's confirmed chain within a bounded latency).
- **Healthy regime:** given enough honest proposers (see below), both chains are live and the confirmed chain is safe, from a bounded healing time (`healthyLive` and `healedSafe` in [`Correct.lean`](ConsensusLean/Spec/Correct.lean); the healing time is `max(GST, 0) + contract_heal·ΔAC`).
- **Outage regime:** take a confirmed chain that a ready validator read at least `(4k + 6)·ΔAC` before an outage lasting at most `(4k − 5)·ΔAC`. It stays part of what ready readers see from `9·ΔAC` after the outage ends (`persists` in [`Correct.lean`](ConsensusLean/Spec/Correct.lean), `OutageTimes` in [`Regimes.lean`](ConsensusLean/Spec/Problem/Regimes.lean), numbers from `goldilocksContract`). Reads closer to the outage are not covered.

Liveness, and safety after healing, also need honest ready proposers often enough; safety after healing needs them only until the healing time. Fix a window length of `X` slots. For the confirmed chain, every window must contain a slot whose proposer is honest and ready. For the finalized chain, every window must contain the start of a pattern of four such slots, at the offsets 0, `finalSlots`, 2·`finalSlots` and 3·`finalSlots`; the later slots may fall after the window. Only windows that start in the required period count, and only if the whole pattern fits before the period and the run end. Each of these proposers must be ready at its slot and stay honest for another `ΔAC`, or until the run ends if that is sooner. Any `X ≥ 1` is allowed when deep finality sources are off; otherwise their depth limits it. (In Lean: `goldilocksContract`, `finalWindow`, `DeepAdmits` and `PatternRecurrence`.)

The statements do not assume that cryptography never fails. If a signature is forged, or honest nodes see two different items with one hash, the guarantees of the three regimes may be lost from then on. Three guarantees hold on every run even then: in honest reads, the finalized chain never rolls back and is a prefix of the confirmed chain, and no read lists a transaction twice. A forgery alone does not break accountable safety, and it exposes only the validator whose signature was forged to a false conviction (`AlwaysRun` in [`Correct.lean`](ConsensusLean/Spec/Correct.lean)).

The definition also rules out vacuous protocols: a protocol that never sends anything, or one whose assumptions can never be met, does not count as correct. In Lean the definition is in [`ConsensusLean/Spec/Correct.lean`](ConsensusLean/Spec/Correct.lean), with `Occurs` for the last point ([`Spec/Occurs.lean`](ConsensusLean/Spec/Occurs.lean)); [`docs/definition.md`](docs/definition.md) gives it in full.

## How the pieces fit

```text
 What a correct protocol guarantees                   Goldilocks paper spec (specs/)
 Spec/Correct.lean, Spec/Occurs.lean                         │  transcribed into Lean
        │                                                    ▼
        │                                             Goldilocks node: finality gadget + available chain
        │                                             Instances/Goldilocks/Spec/
        │                                                    │  as a protocol of the execution model
        │                                                    ▼
        │                                             goldilocksFamily
        │                                             Instances/Goldilocks/Family.lean
        ▼                                                    ▼
 ───────────────────────────────────────────────────────────────────
 GoldilocksCorrect: Goldilocks is correct             Instances/Goldilocks/Statements/Correct.lean
        ▲
        │  proved, checked by Lean's kernel
 Lemmas/, Proofs/, Instances/Goldilocks/{Lemmas,Proofs}/
```

All paths are under `ConsensusLean/`. ePBS Goldilocks has the same structure in `Instances/EpbsGoldilocks/`. A reader checks
what is above the line and the statement itself, not the proofs.

| Protocol concept | Where it is in Lean |
|---|---|
| the guarantees, and the regimes they assume | [`Spec/Correct.lean`](ConsensusLean/Spec/Correct.lean) (`AlwaysCorrect`, `SleepyCorrect`, `HealthyCorrect`) |
| that the assumptions can be met | [`Spec/Occurs.lean`](ConsensusLean/Spec/Occurs.lean) |
| validators, keys, signatures, the adversary, every possible execution | the execution model, [`Spec/Model/`](ConsensusLean/Spec/Model/) |
| network delay `ΔAC`, slow messages, GST, awake and asleep | [`Spec/Problem/Network.lean`](ConsensusLean/Spec/Problem/Network.lean) |
| slots, and the leader of each slot | [`Spec/Blocks/`](ConsensusLean/Spec/Blocks/), [`Spec/Model/Leaders.lean`](ConsensusLean/Spec/Model/Leaders.lean) |
| Goldilocks: finality gadget, available chain, attestations, finality | [`Instances/Goldilocks/Spec/`](ConsensusLean/Instances/Goldilocks/Spec/) |
| who signs what, and what runs at a tick and at a delivery | `goldilocksFamily` in [`Instances/Goldilocks/Family.lean`](ConsensusLean/Instances/Goldilocks/Family.lean) |
| Goldilocks' timing constants (catch-up, healing time, latency) | `goldilocksContract` in [`Instances/Goldilocks/Statements/Correct.lean`](ConsensusLean/Instances/Goldilocks/Statements/Correct.lean) |

The proofs take a detour that a reader can skip. They write the node a second time as a *chain shape*, a generic
description of a slot-based protocol ([`Milestones/Shape/`](ConsensusLean/Milestones/Shape/)), show that it meets the
conditions a chain shape must meet (`MeetsObligations`), and use a general theorem that every such shape is correct.

The certified result is seven Lean statements, listed in [`Challenge.lean`](Challenge.lean):

- `goldilocksCorrect`: Goldilocks is correct with a fixed validator set, at every vote binding;
- `epbsCorrect`: so is ePBS Goldilocks when it counts finality votes with the stock two-thirds rule. Its guarantees on every run and in the sleepy regime hold at any timeout, the healthy ones if the timeout is at least three times the number of FG slots. Its liveness guarantee is about transactions submitted to honest, awake nodes; beacon blocks alone provide it, and it promises nothing about payloads;
- `regimesOccur`, one for each: the conditions these guarantees assume can really occur, so the guarantees are not empty;
- `cutShort`: a run cut short is a run with the same reads, so if a signature is forged or a hash collision seen only later, the guarantees can still be applied to the part before it;
- `goldilocksDynamicCorrect` and `epbsDynamicCorrect`: both protocols stay correct while the validator set changes by dynasties. Faults and accountability are then counted by weight, and when the network is healthy, every finalized deposit and exit takes effect by a public deadline. If you care only about a fixed validator set, you can stop before these two: nothing else reads them or their files.

[`Solution.lean`](Solution.lean) proves them, and [`comparator.json`](comparator.json) tells Lean's comparator to check that it proves exactly these statements, using only Lean's three standard axioms.

The statements about a changing validator set are written in terms of the validator sets that a protocol shows ([`Spec/Dynamic/Correct.lean`](ConsensusLean/Spec/Dynamic/Correct.lean)), not of how it reaches finality. The library also proves an older form of them for a protocol that holds a Goldilocks node, with a few facts about blocks that the certified form does not state ([`DynastyRule/Headline.lean`](ConsensusLean/Instances/Goldilocks/Milestones/DynastyRule/Headline.lean)). That form is not certified.

## What you must trust, and how to check it

You must trust Lean's kernel, the pinned Mathlib, and the files that *state* the claim: the definition, the execution model, the Goldilocks specification that the headline statement reads, and the certified statements. Everything else, including every proof, is checked. [`TRUST.md`](TRUST.md) lists those files and says what each automatic check guarantees.

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get                       # Mathlib's prebuilt files
lake build && lake test                  # the library, then the tests and the statement/axiom pins
RUN_DIR="$(mktemp -d)" scripts/check.sh --fast   # the trust checks; --full adds kernel replay and the comparator
```

CI runs the fast checks on every pull request and push to `main`, and the full checks nightly ([`docs/checks.md`](docs/checks.md)).

## Scope

The generic definition covers growing faults, and Goldilocks is certified under them (`GoldilocksCorrect`); constant faults are the special case where nothing grows.

Not modelled: a corruption delay or forward-secure keys, recovery from compromise, a probabilistic or computational model of adaptive corruption, validators with different weights in the available chain (dynasties weigh finality votes only), probabilistic protocols, proof of work, readers that are not validators, responsiveness, and transaction validity, fees or capacity. Each run has at most one GST and one outage. The full list, with the reasons, is in [`docs/definition.md`](docs/definition.md#scope).

## Repository map

```text
Challenge.lean          the certified statements (proofs left as `sorry`)
Solution.lean           their proofs
comparator.json         how the comparator checks Solution against Challenge
TRUST.md                what you must trust; what each check guarantees
ConsensusLean/          the library: the definition (Spec/), the statements, the proofs, Goldilocks (Instances/)
ConsensusLeanTest/      tests, grouped by layer and by Goldilocks component; the statement and axiom pins
specs/                  the Goldilocks specification (LaTeX)
docs/                   the definition in full, the checks, the layout, the roadmap, the Goldilocks mapping
scripts/                the check suite (scripts/check.sh) and its tools and fixtures
lakefile.toml, lean-toolchain, lake-manifest.json    Lake build configuration and pinned versions
ConsensusLean.lean, ConsensusLeanTest.lean           generated library roots (they import every module)
CONTRIBUTING.md, AGENTS.md (= CLAUDE.md)             how to contribute, for people and for agents
LICENSE                 Apache-2.0
```

## Read more

- [`docs/definition.md`](docs/definition.md): the definition of a correct protocol in full: every guarantee, the network rule, the regimes, the numbers, what the execution model fixes, and the scope.
- [`docs/goldilocks-mapping.md`](docs/goldilocks-mapping.md): from each claim of the Goldilocks paper ([`goldilocks-claims.tex`](specs/goldilocks/tex/goldilocks-claims.tex)) to its Lean statement and proof.
- [`docs/roadmap.md`](docs/roadmap.md): every milestone and its status.
- [`docs/layout.md`](docs/layout.md): how the code is organised, and where a new file goes.
- [`docs/change-a-rule.md`](docs/change-a-rule.md) and [`docs/new-protocol.md`](docs/new-protocol.md): how to change a protocol rule, and how to add a protocol or a variant.
- [`docs/checks.md`](docs/checks.md): the checks and CI.

Licence: Apache-2.0 ([`LICENSE`](LICENSE)).
