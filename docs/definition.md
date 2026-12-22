# The definition of a correct consensus protocol

This document states, in full, what the certified statements mean: the statements themselves, the definition
of a correct protocol (`CorrectProtocol`), the network rule, the regimes, the numbers a protocol supplies, what
the execution model fixes, the assumptions the model makes about the world, and the scope. The README gives
the summary; `TRUST.md` says what is trusted and what the checks guarantee.

The definition has three levels, named L0, L1 and L2 below. **L0** (`ConsensusLean/Spec/Problem/`) defines a
correct protocol for an abstract system: runs, reads, a communication log and the regimes. **L1**
(`ConsensusLean/Spec/Model/`) is the execution model: validators with keys, signatures, the engine that runs a
protocol's code, and `sysOf`, which turns a protocol into an L0 system. **L2** (`ConsensusLean/Spec/Shape/`) is
the chain shape: slots, proposers, votes and a state machine, compiled to an L1 protocol (`compiled`).

## The headline statement

`Challenge.lean` certifies six statements:

- `GoldilocksCorrect` and `EpbsCorrect`: Goldilocks and ePBS Goldilocks are correct, with a fixed validator set and
  the stock FG quorum rule;
- `GoldilocksRegimesOccur` and `EpbsRegimesOccur`: the assumptions of those two can be met;
- `CutShort`: a run cut short is a run with the same reads, so if a signature is forged or a collision seen only later,
  the guarantees can still be applied to the part before it. It holds for every protocol;
- `MeetsObligations`: the blocks of Goldilocks meet the shape obligations below.

The headline of Goldilocks and its regimes are in `ConsensusLean/Instances/Goldilocks/Statements/Obligations.lean`
(in namespace `Consensus.Goldilocks`), next to the endpoint `MeetsObligations`:

```lean
/-- **Goldilocks meets the obligations**, the concrete endpoint: for every setup with the stock FG
quorum rule and every assumption set (the FG delay, signing-gap and release-gap bounds and
timeout), the Goldilocks family at the setup's vote binding meets the obligations as an
Ebb-and-Flow protocol, for every finite validator type, including the empty type (its schema
provides exactly the final, stable and available capabilities; available and stable are both the
`confirmed` output) at the contract `goldilocksContract A (contract_coefficients S A)`, every
number of which is fixed above. -/
def MeetsObligations : Prop :=
  ∀ (S : Setup) (_ : ∀ gp, S.quorum gp = .stock gp.n gp.hn) (A : ContractAssumptions S),
    ShapeObligationsAs .ebbAndFlow (goldilocks S)
      (goldilocksContract A (contract_coefficients S A))

/-- **Goldilocks is correct.** It provides all three ledgers (available and stable are one output),
and for every setup `S` that counts FG quorums with the stock rule:

* it is always correct (`AlwaysRun`): among other things, conflicting final reads convict a third of
  the validators, or honest nodes saw a hash collision;
* for every assumption set `A` (the FG delay, signing-gap and release-gap bounds, the timeout and
  the deep-source depth), it is correct when sleepy and when healthy, at the numbers and leader
  patterns of `goldilocksAdvert A`: a sleepy majority, and fewer than a third of all validators and
  fewer than half of every nonempty voting committee faulty when healthy.

The numbers are admissible (`Params.Admissible`), which the statement does not repeat: the fractions
are the optimal ones, the catch-up is 19 delays, and the outage budget `4k − 5` is positive at every
`k ≥ 2`.

The finite set of validators and the environment are any. -/
def GoldilocksCorrect : Prop :=
  (∀ c, (schema.output c).isSome) ∧
  ∀ S : Setup, (∀ gp, S.quorum gp = .stock gp.n gp.hn) →
    AlwaysCorrect (goldilocksFamily S) (goldilocksTxs S) (1 / 3) ∧
    ∀ A : ContractAssumptions S,
      (goldilocksAdvert A).params.OptimalFaultTolerance ∧
      SleepyCorrect (goldilocksLeaders S) (goldilocksAdvert A) ∧
      HealthyCorrect (goldilocksLeaders S) (goldilocksAdvert A)

/-- **The regimes of `GoldilocksCorrect` occur**, among any finite set of validators large enough
for the fractions (`Params.Room`; here at least five). -/
def GoldilocksRegimesOccur : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V],
    (∀ gp, S.quorum gp = .stock gp.n gp.hn) → (goldilocksAdvert A).params.Room (Fintype.card V) →
      Occurs (goldilocksLeaders S) (goldilocksAdvert A)
        (regimes (goldilocksLeaders S) (goldilocksAdvert A)) V
```

`goldilocksFamily S` (`Instances/Goldilocks/Family.lean`) is the Goldilocks node written directly as a protocol: who
signs in each role, what runs at a tick and at a delivery, and the node's handlers. `goldilocksLeaders S` names its
slot grid, each slot's proposer role and the committee the regimes watch. `goldilocksAdvert A` holds the numbers and
the leader patterns.

The assumption set `A` is a `ContractAssumptions S`. With signing and release gaps 0 and deep sources
off, its timing conditions are `fgSlots ≥ 2` and `3·fgSlots ≤ δ_t`. In general the signing and release waits are bounded by gaps `G` and `R`
(`sign_liveness`, `release_liveness`), the timeout satisfies `3·finalSlots ≤ δ_t` with
`finalSlots = ⌈(4·fgSlots + R + G)/4⌉` (`ContractAssumptions.finalSlots`), and with deep sources on the depth meets
`deep_final`.

The proof goes through the shape layer, which a reader of the headline can skip. The generic statement
`ObligationsSufficient` below, applied to the endpoint `MeetsObligations` without its profile label (`.2`), gives the
system-level `CorrectProtocol` of the compiled shape. `correct_iff_compiled` carries that to `goldilocksFamily S`, which
equals `compiled (goldilocks S)`; `SleepyCorrect.of_system`, `HealthyCorrect.of_system` and `occurs_of_realizable` give
the sleepy and the healthy guarantees and the regimes on single runs. The guarantees on every run need no regime and no
unforged signature; `goldilocks_always` proves them from the rules of a run. The endpoint's slashing-protection obligation
`GuardIdleAlways` is `Simulation.guardIdle`: only an attestation the node signed itself can conflict, a poll returns it
when signed or later when held, and the node's FG record never signs two that conflict (`FG.client_safety`).

## The statements

`ConsensusLean/Statements/Review.lean` holds the five generic statements, copied verbatim below
(in namespace `Consensus.Review`, opening `Consensus.Shape`, `Consensus.Model`, and `Consensus.Blocks`):

```lean
/-- **The review statement (L2 ⇒ L0).** Every shape instance that meets its obligations is a correct
protocol (L0 `CorrectProtocol`) for every finite validator type. Exactly the type of
`Consensus.Shape.ShapeObligations.correct`. -/
def ObligationsSufficient : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    {F : ChainShapeFamily O Info} {K : Contract ProgressReq}, ShapeObligations F K →
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      CorrectProtocol (sysOf O (compiled F) V) (shapeProgress F V) K

/-- **The review statement on a class of runs.** For every predicate `Q` on environment points,
every shape instance that meets its obligations on the runs whose point satisfies `Q`
(`ShapeObligationsOn`) is a correct protocol on those runs (`CorrectProtocolOn`: the property table
there, with the adequacy and realizability of the whole system) for every finite validator type. At
`Q = fun _ p => p.ConstantFaults` it implies the review statement of the static adversary at full
strength, plus the adequacy and realizability (growth witnesses included) of the whole growing-fault
system. Exactly the type of `Consensus.Shape.ShapeObligationsOn.correct`. -/
def ObligationsSufficientOn : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    {F : ChainShapeFamily O Info} {K : Contract ProgressReq} (Q : ∀ V : Type, EnvPoint V → Prop),
    ShapeObligationsOn F K Q → ∀ (V : Type) [Fintype V] [DecidableEq V],
      CorrectProtocolOn (sysOf O (compiled F) V) (shapeProgress F V) K (Q V)

/-- L2 beyond `CorrectProtocol`: with a validator count satisfying `Params.Room`,
a family whose progress fits its skeleton and
an admissible, progress-tolerant contract have active witnesses, including the bad-proposer witness
that gives `ProgressTolerant` its meaning (`RealizableActive.badProposer`). `ShapeObligations F K`
carries the three premises as fields. Exactly the type of `Consensus.Shape.regimes_realizable`. -/
def RegimesRealizable : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    (F : ChainShapeFamily O Info) (K : Contract ProgressReq),
    K.params.Admissible → ProgressFits K F → ProgressTolerant O K →
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      K.params.Room (Fintype.card V) → RealizableActive F K V

/-- L1: the system's log is the engine's communication. Exactly the type of
`Consensus.Model.sysOf_log_faithful`. -/
def LogFaithful : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    (r : (sysOf O F V).Run),
    (∀ v o t, ((sysOf O F V).log r).sent v ⟨r.1, o⟩ t ↔ r.2.releases v o t) ∧
    (∀ v o t, ((sysOf O F V).log r).recv v ⟨r.1, o⟩ t ↔ r.2.receives v o t) ∧
    (∀ v m t, ((sysOf O F V).log r).sent v m t ∨ ((sysOf O F V).log r).recv v m t →
      ∃ o, m = ⟨r.1, o⟩) ∧
    ((sysOf O F V).log r).inbox = r.2.inbox

/-- L1: on valid runs, for a node honest at the deadline and deadlines in the horizon, L0 `Held`
is engine `Run.Served`. Exactly the type of `Consensus.Model.Run.held_iff_served`. -/
def HeldIffServed : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O} {E : Env V}
    (rho : Run F E), rho.ExecutionValid → ∀ (o : (protoOf F E).Object) {w : V} {d : Time},
    w ∉ rho.faultyAt d → d ≤ rho.horizon →
      (CommLog.Held rho.point rho.log w o d ↔ rho.Served w o d)
```

At `Q = fun _ p => p.ConstantFaults`, `ObligationsSufficientOn` is the review statement of the static
adversary at full strength (with, in addition, the adequacy and growth realizability of the growing-fault
system); the growing-fault statements are additional to it.

The obligations premise is `Consensus.Shape.ShapeObligations`, from
`ConsensusLean/Spec/Shape/Obligations.lean`:

```lean
structure ShapeObligations (F : ChainShapeFamily O Info) (K : Contract ProgressReq) : Prop where
  /-- The chain-level claims (proved by the protocol). -/
  claims : ShapeClaims F K
  /-- The numbers are admissible. -/
  admissible : K.params.Admissible
  /-- A final or an available output is provided. -/
  serves : O.Serves
  /-- The progress requirements fit the skeleton. -/
  progressFits : ProgressFits K F
  /-- Every provided output tolerates arbitrary numbers of validators not
  ready and a bad proposer slot in every window. -/
  progressTolerant : ProgressTolerant O K
  /-- Slashing protection never fires on a valid run (non-framing). -/
  guardIdle : GuardIdleAlways F
```

`ShapeObligations` carries the admissibility, progress-fit and progress-tolerance premises of
`RegimesRealizable`, as well as the protocol's claims, its served-output condition and its own
slashing protection (`GuardIdleAlways F`: for every finite validator type, every valid run of
the compiled family satisfies `Model.Run.GuardIdle`). The engine has no slashing protection, so
this obligation is what gives `CorrectProtocol` its non-framing row.

**Profiles.** An endpoint states which standard capability set the protocol provides, as a checked
label (`ConsensusLean/Spec/Problem/Profile.lean`, `ConsensusLean/Spec/Shape/Obligations.lean`):

```lean
inductive Profile where
  | ebbAndFlow  -- final, stable and available
  | bft         -- final only
  | available   -- available and stable, no final

def Profile.Matches (p : Profile) (O : OutputSchema) : Prop :=
  ∀ cap, (O.output cap).isSome = p.provides cap

def ShapeObligationsAs (p : Profile) (F : ChainShapeFamily O Info) (K : Contract ProgressReq) : Prop :=
  p.Matches O ∧ ShapeObligations F K
```

The match is exact (a capability of the profile is provided, every other one is not) and compares
capabilities only: the output type is not fixed, outputs may alias (Goldilocks serves available and
stable by one `confirmed` output) and identifiers that serve no capability are allowed. The three
profiles are not exhaustive: an available-only schema matches none, and `ShapeObligations` and
`CorrectProtocol` apply to it unchanged. A profile is a label, not a property set: `Behaviour`
selects its rows from the schema alone, so the label adds no claim and removes none, and
`ObligationsSufficient` stays the one generic review statement. The Goldilocks endpoint is
`ShapeObligationsAs .ebbAndFlow`; the label is decided by its fixed schema, so the labelled endpoint
is equivalent to the unlabelled one.

`ShapeObligations.correct` combines three theorems. `refinement` gives `Behaviour`;
its bridges are `ledgerTrace` (reads are `ledgerOf` of the output chains)
and `proposalLive_txLive` (proposal liveness and partial synchrony give
transaction liveness; it needs catch-up `≥ ΔAC`, `Admissible.catchUp_pos`, so a
ready proposer was awake over the delivery interval before its release). `sysOf_adequate` gives `Adequate`.
`regimes_realizable` gives `RealizableActive`, hence `Realizable`
(`RealizableActive.toRealizable`; its stress witness keeps keys `1` and `2`
awake and the rest asleep; its L2-only `badProposer` witness puts a faulty
proposer slot in every progress window). Corollary
(`ConsensusLean/Main.lean`, `ShapeObligations.activeService`): a final or
available output puts a relayed transaction into another honest node's
read on a clean healthy witness (`ActiveService`). A silent service or empty
outputs therefore cannot meet the obligations, for every protocol.

## The definition of a correct protocol

The headlines use the definitions of `ConsensusLean/Spec/Correct.lean` and `ConsensusLean/Spec/Occurs.lean`, which are
stated on single runs of the execution model. A run follows the rules of a run (`Run.StructuralValid`: the schedule, the
sleep rules and an admissible selection). The rules assume nothing about signatures, hashes, the network or faults. The
guarantees come in three groups, by what they assume:

- **`AlwaysCorrect F txs α`**, on every run (`AlwaysRun`): final is a prefix of stable and stable of available; final never
  rolls back; no read lists a transaction twice; nodes invent no transaction; conflicting final reads convict `α·n`
  validators; no validator is framed. Each guarantee names the cryptographic failure that lifts it, if there is one. What an
  honest node reads was submitted or relayed to some node, or the reader has seen it in an object signed by a faulty
  validator. `txs` lists transactions that an object contains or commits to (`goldilocksTxs`, `epbsTxs`); a reader has
  to check these two functions, because one that lists too much weakens the guarantee.
- **`SleepyCorrect L K`**, when the network is synchronous and enough of the awake validators are honest (`Sleepy`), and
  for stable reads through a bounded outage (`Outage`): `SleepyRun`, or a signature was forged or two items collided.
- **`HealthyCorrect L K`**, from some time after the network becomes synchronous, with few faults and every honest
  validator awake (`Healthy`): `HealthyRun`, or a signature was forged or two items collided.

`Run.Forgery` is a signature that a node accepted from a validator honest at that time, which that validator had not
released. `Run.HashCollision` is two different observed items with one hash.

**`Occurs L K R V`** says that the regimes `R` are not empty: each holds on some run without a forgery or a collision,
with a static adversary and with one that compromises validators during the run, and with a transaction or a read at
stake. `L : Leaders F` is the slot grid, each slot's proposer role and the watched committee; `K : Advert` is the numbers
and the leader patterns.

**Nodes discard what unselected keys sign.** An arriving object reaches the protocol only if every signature in it is by
a key selected for the role it signs in (`Run.accepts`). A node acts on `Run.events`, the schedule without the objects
it discards. This check and a node's check of a membership proof (`Run.membership`) are taken to be exact:
they are the assumptions about cryptography without a failure case.

**The system-level definition gives the regime guarantees.** The generic statements, and the rest of this section, use
the older form `CorrectProtocol`, stated for an abstract system with an abstract progress reader. For leaders that name
the committee the protocol declares, its property table gives `SleepyCorrect` and `HealthyCorrect`, and its witnesses
are equivalent to `Occurs` (`ConsensusLean/Lemmas/Model/OneRun.lean`, untrusted). Both protocols meet that condition by
definition. `AlwaysCorrect` says more than the table: it also covers runs with forged signatures, repeated and invented
transactions. The one-run form does not restate `Laws` and `Adequate`, because they hold for every protocol of the model
(`sysOf_laws`, `sysOf_adequate`).

### The system-level form

A protocol is **correct** when its system `S` (with its progress reader `X`)
meets a contract `K` that supplies **only numbers**:

```lean
structure CorrectProtocol (S : System V) (X : Progress S Prog) (K : Contract Prog) : Prop where
  behaviour  : Behaviour S X K                    -- the fixed property table, under fixed regimes
  adequate   : S.Adequate X                       -- the system is not vacuous
  realizable : K.params.Room (Fintype.card V) → Realizable S X K  -- every regime is met, with active claims
```

(`ConsensusLean/Spec/Problem/CorrectProtocol.lean`.) All three parts are L0 definitions. The
property list, the regimes, the network rule and the thresholds' admissible
range are fixed. An instance chooses only the numbers in `Params`, and a
progress requirement for each capability and index. It writes no predicate
that a claim or regime evaluates.

- **`Behaviour`** is the property table below. Each property holds on every
  valid run in its regime, unless the run's excuse holds (`System.Holds`; in
  the model the excuse is an observed hash collision). Non-framing, nesting and
  final monotonicity have no such escape (`System.HoldsAlways`). There are no other
  escapes. `Behaviour` also bundles the system's laws (`S.Laws`), the
  numbers' admissibility (`admissible`) and the schema condition (`serves`).
- **`Adequate`** rules out a system that is vacuous by construction:
  - `admits`: every environment has admissible external data;
  - `covers`: every environment point with `0 ≤ horizon`, every admissible external
    datum and every GST `g` have a valid, excuse-free run with that point.
    Its log is eager from `g`: synchronous for `g ≤ 0`, asynchronous before
    `g`, silent for `g` past the horizon. The run carries every progress
    requirement that held for the point and the data, and preserves that
    datum's selected population at every observation time;
  - `prefixClosed`: the prefix of a valid run up to any `b ∈ [0, horizon]` is a valid run
    with the same reads, views and log up to `b`, no new excuse, and the same
    progress on windows that end by `b`. It preserves the original run's
    selected population at every time, not just times up to `b`.
- **`Realizable`** (a validator count satisfying `Params.Room`): every regime is met by a clean
  witness. A witness is valid, has no excuse, and has a faulty and an honest
  validator. The witnesses exist at every `ΔAC > 1` (healthy: with slow messages
  within `slowDelay·ΔAC`), at every GST `g ≥ 0` (healthy: with a
  log that is silent before the GST), and for outages armed arbitrarily late.
  Each witness has active claims (the sleepy and healthy witnesses bundle
  regime, progress and `TxLiveActive` as `SleepyLive` and `HealthyLive`):
  - `TxLiveActive`: a transaction to serve, read by a different honest node
    that was never submitted it;
  - `SafeActive`: two ready readers, one of them at two times;
  - `OutageActive`: a ready source, a real sleeper inside the window and a
    reader ready from the recovery point `b₁ + recovery·ΔAC`.

  A **stress witness** exercises liveness with many honest validators
  asleep, so a progress requirement cannot quietly demand near-full
  participation. For every provided available or stable output and every
  validator count satisfying `Params.Room`, at *one* index for each eligible `k`
  (it may depend on the validators, capability and `k`, not on
  `ΔAC`):
  - `sleepyStress`: at every `ΔAC > 1`, a sleepy witness where at most
    `k` honest validators are awake at any one time, for every `k ≥ 2` with
    `θ·(k + 1) < k`, with `prog[0, horizon]` and
    `TxLiveActive`.

  The healthy regime is full participation, so it has no stress witness.

  A contract whose available progress is "at most one validator not ready"
  at every index is therefore not realizable
  (`notReadyAtMost_one_not_realizable`), nor is any bound below `n − 2` at
  every index (`notReadyAtMost_below_not_realizable`): a protocol that
  needs a fixed fraction of the validators awake is not dynamically
  available.

For shape protocols, `ShapeObligations.correct` (L2) proves all three parts. The correct
protocols we accept are
`CorrectProtocol (sysOf O (compiled F) V) (shapeProgress F V) K`, for every finite `V`.

### The property table (`Behaviour`)

Notation (the `System` accessors of `Regimes.lean`): `c = cDur = catchUp·ΔAC`;
`heal(cap,i,g) = max g 0 + heal cap i·ΔAC`; `ready(g) = max g 0 + c + 1`;
`lat = latency cap i·ΔAC`;
`prog[a,b]` = the progress requirement of `cap` at index `i` on `[a, b]`;
`HC` = the excuse.

| Output | Property | Regime | Claim (`∨ HC` unless "always") |
|---|---|---|---|
| all | non-framing | always | a validator honest at `d` is never convicted by the evidence nodes saw while honest by `d` |
| all | nesting | always | `final ⪯ stable ⪯ available` in every honest read, at every cut |
| final | no rollback | always | `Monotone final 0` |
| final | accountable safety | every environment and network (premise `True`) | two conflicting honest reads convict `≥ α·n` from their own two views (local) |
| all | healthy liveness (`healthyLive`) | `Healthy g ∧ prog[ready g, horizon]` (progress of that capability) | `TxLive c g heal(cap,i,g) lat` |
| available, stable | sleepy safety | `Sleepy` | `ReadySafe c g 0` |
| available, stable | sleepy liveness | `Sleepy ∧ prog[0, horizon]` | `TxLive c g 0 lat` |
| available, stable | healed safety ("stay in recovery") | `Healthy g ∧ prog[ready g, heal]` | `ReadySafe c g heal` |
| stable | outage resilience | `Outage T b₀ b₁` | `ProtectedReadyFrom c stable target T (b₁ + recovery·ΔAC)` |

One field per row (`finalAccountable`, `healthyLive`, `sleepySafe`, `sleepyLive`,
`healedSafe`, `persists`). Derived in L0 (`CorrectProtocol.*`,
`ConsensusLean/Lemmas/Problem/Facts/CorrectProtocol.lean`; `Agree`, `Safe`, `FaultsBelow`,
`ReadySafeUpTo` are in `ConsensusLean/Lemmas/Problem/Derived.lean`):

| Theorem | Statement |
|---|---|
| `final_agree` | `FaultsBelow α` ⇒ `Agree final 0 ∨ HC`, in any network |
| `final_safe_healthy` | `Healthy g` ⇒ `Safe final 0 ∨ HC` (uses `β ≤ α`) |
| `persists_final_compatible` | through an outage, the stable read at `T` and the final read of a reader ready from `b₁ + recovery·ΔAC` are compatible |
| **prefix forms** `sleepySafe_prefix` | `SyncUntil b ∧ SleepyOn θ c 0 b`, and the selected committees sleepy on the prefix point through `b` ⇒ `ReadySafeUpTo c g 0 b ∨ HC`: the past is safe whatever happens after `b` |
| `healedSafe_prefix` | partial synchrony with GST `g` for deadlines up to `b`, `HealthyOn β g b`, `CommitteeHealthyOn βK [max g 0, b]`, `prog[ready, heal]` and `heal ≤ b` ⇒ `ReadySafeUpTo c g heal b ∨ HC` |
| `outage_prefix` | the outage regime up to `b` ⇒ protection of ready readers at reading times in `[b₁ + recovery·ΔAC, b]` ∨ HC |

`TxLive c g start D` covers every submission: a transaction submitted to an
awake honest node by `t` is in the `g`-read of every ready reader at every
`t' ∈ [max t start + ΔAC + D, horizon]`. Safety has one body,
`AgreeAmong R`/`MonotoneAmong R` for a reader predicate `R` checked at each
cut: `Agree`/`Monotone` (and `Safe`) take honest readers; `ReadySafe` takes ready readers
only: honest, and awake throughout `[max 0 (t − c − 1), t]`. A node that
has been asleep for long may still hold an old fork. `ProtectedReadyFrom`
works as follows. Take a node **ready** at `T` and its `stable` read at `T`.
That read is a prefix of the `target` read (the available output if
provided, else the stable output) at every `t ∈ [b₁ + recovery·ΔAC, horizon]`,
for every node ready at `t`. The outage regime has no absolute participation
premise: at every run time it requires η-sleepy participation with catch-up
`c_out = max c (η·ΔAC − 1)`, both in the population and in every nonempty
committee selected in the look-back at a nonnegative time. Readiness for this
participation bound covers the whole look-back; validators may sleep and wake
within it, but those not ready count against the threshold. Readers retain
the original catch-up `c = catchUp·ΔAC`.

An outage run is partially synchronous with GST `b₁` (`OutageNet b₀ b₁`
contains `PSync b₁`), so the after-GST rows apply with `g = b₁` when their
other premises hold.

### The network rule (`ConsensusLean/Spec/Problem/Network.lean`)

The delivery rule is normal delivery (`CommLog.Delivers.msgs`):

> every ordinary (not slow) message an honest node sends at `t` is received, strictly before the
> delivery bound, by every honest node that is awake over the delivery
> interval, and is re-served, strictly before the bound, to nodes that wake
> later.

The delivery interval is half-open, `[t, max(t, GST) + ΔAC)`, as in the paper's
`Sync`; on integer time "strictly before `d`" is "by `d − 1`". Formally, for a
deadline function `dl` (`max a GST + ΔAC − 1` in partial synchrony): for every
start `a ≥ t`, every honest node awake throughout `[a, dl a]` holds the message
at `dl a`. At `a = t`: a node awake over `[t, max(t, GST) + ΔAC − 1]` has it by
`max(t, GST) + ΔAC − 1`, so its tick at `max(t, GST) + ΔAC` (which runs before the
deliveries of that time) reads it. At a later `a`: a node that wakes at `a` and
stays awake has it by `max(a, GST) + ΔAC − 1`, not at the wake itself (no instant
re-delivery; tests `waker_within_bound`, `waker_not_instant`). At `ΔAC = 1` this
is same-time delivery; realizability starts at `ΔAC = 2` (`Realizable`), and
every behaviour claim holds at every `ΔAC ≥ 1`.

**Slow messages.** The environment has one message bound, `ΔAC`. A protocol may mark some of
its messages as slow (`Protocol.slow`, default none). For model runs the log's class
`CommLog.slow` is filled only from it (`Run.log`, `tagLog`), so no theorem or regime about
the model can choose another one (an abstract L0 `System` fixes its own). `Delivers.msgs`
covers every message that is not slow. Slow messages are owed only by `SlowWithin D g`:
within `D` after both their sending and GST `g`. Only the healthy regime asks for it, with
`D = slowDelay·ΔAC`; the sleepy and outage regimes owe nothing for slow messages. For
Goldilocks the slow messages are the standalone attestations and the relay wrappers of
attestations only. A block, or a relay wrapper that also carries a block or a vote, is an
ordinary message, so the attestations inside it arrive with it, within `ΔAC`.

- "Has it at `d`" is `Held`. The node sent or received the message
  at some `t' ≤ d`, and did not wake in `(t', d]`. Receipt at the deadline
  itself counts. A restart loses earlier receipts.
- **Transactions** (`Delivers.txs`), the same rule at `dl` (bound `ΔAC`): a transaction submitted at
  `τ ≥ 0` to an awake honest node is held (`TxHeld`, in the inbox at some
  `τ' ∈ [0, d]`) at `dl a` by every honest node awake throughout `[a, dl a]`,
  for every `a ≥ τ`.
- Sends are covered at every time, negative ones included. Submissions are
  covered from `0`. With `SendsFromZero` (in `DerivedFacts`; true of every valid model run),
  `PSync 0` is synchrony (`PSync.syncUntil_zero`).
- Receipt is a network service, not protocol use. In the model, what arrives
  is processed at the delivery, which may run the protocol's delivery duties
  and release at once; a tick first reads it at the node's next tick, at the
  latest the tick at the bound itself.

Instances: `PSync g` (deadline `max a g + ΔAC − 1`), `SyncUntil b` (deadline `a + ΔAC − 1`, for
deadlines up to `b`), and `OutageNet b₀ b₁ = SyncUntil b₀ ∧ PSync b₁`, all for transactions and
messages that are not slow. Every delivery obligation (both clauses in every instance, and
`SlowWithin`)
applies only when its deadline is within both the cut and the horizon: a
`SyncUntil b` with `b` past the horizon still promises nothing after the
horizon. `PSync.mono` (tests): a later GST is weaker.

`EagerFrom g` is the shape of the canonical log: every honest send at `t` is
received at every awake time in `(max t g, horizon]`, and no message is
received before `g` ("silent" refers to message receipts only:
`EagerFrom.txs` still relays transaction inboxes at once). It meets an
instance only under these hypotheses:
- `EagerFrom.delivers`: `Delivers dl cut` for any `dl` with
  `∀ a, max a g < dl a`;
- `EagerFrom.psync`: `PSync g'` for `g ≤ g'` and `ΔAC > 1`;
- `EagerFrom.syncUntil`: `SyncUntil b` for every `b`, given `g ≤ 0`,
  `SendsFromZero` and `ΔAC > 1`.

It does not imply an arbitrary `SyncUntil b` or `OutageNet b₀ b₁`. Example:
`ΔAC = 1`, `g = 10`, an honest send at `0` and an honest receiver awake
throughout; an eager-from-10 log may first deliver at `10`, missing the
synchronous deadline `0` (`a + ΔAC − 1` at `a = 0`).

**Forwarded adversarial messages and equivocation.** Delivery is promised
for honest sends. An honest node that re-releases an adversarial object
(forwarding it, or embedding it in its own release) makes an **honest send**,
so that object is delivered by the rule. Adversarial messages therefore get
delivery guarantees as soon as one honest node forwards them. The network is
never asked to deliver an unbounded number of equivocations that no honest
node sends: what honest nodes forward, and so how many equivocations are
relayed, is the concrete protocol's job. The model does not include a weaker
"knowledge of equivocation" service. Under that service, an honest receipt
of a message with equivocation key `κ` would only guarantee every awake
honest node the same message **or an equivocating pair with key `κ`**, so
one witness per equivocation key would suffice. That service needs a real
equivocation key or relation on messages, not just two distinct messages
that share a key. It is a possible later extension.

### The regimes, as formulas (`ConsensusLean/Spec/Problem/Regimes.lean`)

Here `p` is the environment point (awake profile, honest set, horizon,
submissions), `L` is the run's log, `n = |V|`, `ready_t = readyAt c t` and
`faulty` is the complement of the honest set.

Sleepy and Healthy also read the selected committees from the external data `X`.
Sleepy adds `CommitteeSleepyOn` with no look-back, the same reader catch-up,
and look-ahead `committeeAhead·ΔAC`. Healthy adds a committee fault bound:
for every nonempty committee selected at `t ∈ [max g 0, horizon]`,
`|faulty_horizon ∩ K t| < βK · |K t|`.
Population conditions below remain unchanged. At full selection the population
bound implies the committee bound when β ≤ βK; the standard values ⅓ and ½
satisfy it.

| Regime | Definition |
|---|---|
| `System.Sleepy X` | `L.PSync p 0 ∧ ∀ t ∈ [0, horizon], θ·(\|ready_t\| + f_d) < \|ready_t\|` on the view retained through `d = min (t + ahead·ΔAC) horizon` (ready at `t` and honest at `d`; `f_d` compromised by `d`) `∧ CommitteeSleepyOn selected θ 0 c (committeeAhead·ΔAC) 0 horizon` |
| `System.Healthy X g` | `L.PSync p g ∧ f_horizon < β·n ∧ (∀ t ∈ [max g 0, horizon], every validator honest at t is awake at t) ∧ L.SlowWithin p (slowDelay·ΔAC) g ∧ CommitteeHealthyOn selected βK (max g 0) horizon` (full participation; awake, not ready) |
| `System.Outage X T b₀ b₁` | `OutageTimes ∧ L.OutageNet p b₀ b₁ ∧ EtaSleepyOn θ (η·ΔAC) c_out (ahead·ΔAC) 0 horizon ∧ ∀ δ ∈ [0, η·ΔAC], CommitteeSleepyOn (fun t => selected (max 0 (t − δ))) θ (η·ΔAC) c_out (committeeAhead·ΔAC) 0 horizon`, with `c_out = max c (η·ΔAC − 1)` |
| `CommitteeSleepyOn K θ η c W 0 horizon` | at each `t` with `K t` nonempty, on the view retained through `t + W`: the η-sleepy inequality (plain sleepy for `η = 0`) with every set intersected with `K t` |
| `CommitteeHealthyOn K βK a b` | at each `t ∈ [a, b]` with `K t` nonempty, `\|faulty_b ∩ K t\| < βK·\|K t\|` (selection at `t`, faults charged at `b`) |
| `OutageTimes` | `0 ≤ T ∧ T + lag·ΔAC ≤ b₀ ∧ b₀ ≤ b₁ ∧ b₁ ≤ b₀ + budget·ΔAC` |
| η-sleepy at `t` (`η > 0`) | `θ·\|ready_t ∪ awakeIn [max 0 (t − η·ΔAC), t] ∪ faulty\| < \|ready_t\|` on the same retained view (one fixed partition, so the union keeps identities) |

The committee clause evaluates readiness and faults at observation time `t`,
but selects the committee at each `s ∈ [max 0 (t − η·ΔAC), t]`. Faults are charged
at `min (t + committeeAhead·ΔAC) horizon`. Empty committees impose no condition.
The population clause uses `ahead` instead, and both use `c_out` for readiness.
Goldilocks sets `η = 12k + 7`, `θ = ½` and both look-aheads to `5`; its endpoint's
reader catch-up stays `19ΔAC`.

With `η = 0`, η-sleepy is plain sleepy and `c_out = c` (tests: `System.outage_eta_zero`).
For `η > 0`, every validator awake at some time
in the look-back window counts against the threshold, even one that was
never ready. For `0 ≤ θ`, `0 < η`, `0 ≤ c` and `0 ≤ t`, η-sleepy implies the
awake-count form (tests: `EtaReadyAbove.awakeForm`). The look-back is clamped at `0`: no
participation history before time `0` is assumed. The GST is a parameter of
the regimes, not of the environment. Weaker thresholds keep each regime
(tests: `System.*.of_le`).

### Numbers: `Params`, `standard`, `Admissible`

```lean
structure Params (Idx : Type) where
  catchUp : Nat   -- reader catch-up c = catchUp·ΔAC
  θ β βK α : ℚ -- sleepy, population and committee healthy bounds, accountable fraction
  lag budget η : Nat                         -- outage arming lag, budget, look-back (ΔAC-coefficients)
  recovery : Nat                             -- outage recovery delay (ΔAC-coefficient)
  heal latency : Capability → Idx → Nat      -- heal point after max g 0; transaction latency
  slowDelay : ℕ+                             -- healthy regime: slow messages within slowDelay·ΔAC (larger = weaker premise)
  ahead : Nat                                -- population fault look-ahead (ΔAC-coefficient)
  committeeAhead : Nat := 0                  -- committee fault look-ahead (ΔAC-coefficient)
def Params.standard (catchUp lag budget heal latency) :=
  { catchUp, θ := ½, β := ⅓, βK := ½, α := ⅓, lag, budget, η := 0,
    recovery := 0, heal, latency, slowDelay := 1, ahead := 0, committeeAhead := 0 }
structure Params.Admissible (P) : Prop :=
  1 ≤ catchUp,  0 ≤ θ < 1,  0 < β,  0 < βK,  β ≤ α ≤ 1,  1 ≤ budget
```

Correctness admits non-optimal fractions. `Params.OptimalFaultTolerance` separately states
`θ = ½`, `β = ⅓` and `βK = ½`; it leaves accountability `α` unpinned.
Accountability retains `β ≤ α ≤ 1`, so healthy faults are below the accountable fraction.
There is no ordering between `β` and `βK` in admissibility: full-selection healthy equivalence
takes `β ≤ βK` explicitly, which standard and Goldilocks fractions satisfy.
The proofs of the healthy claims require `β ≤ ⅓` (for a fixed validator set) and
`CommitteeHalfFit` (`βK ≤ ½`); these do not restrict the definition of correctness.

`Params.Room P n` is `θ·n < n − 2 ∧ 1 < β·(n − 1) ∧ 1 < βK·(n − 1)`, over rationals.
Admissibility permits some such `n`. At the optimal fractions this is exactly `5 ≤ n`,
and the stress clause is equivalent to asking for at most two awake honest validators.
For other fractions both realizability bounds follow the contract instead of imposing optimality.
`standard_admissible` shows that the standard numbers are admissible. The
other numbers are not bounded and carry part of the verdict: a larger
`catchUp` means fewer ready readers, a larger `lag` an earlier protected source
(`T ≤ b₀ − lag·ΔAC`, a stronger premise),
a larger `η` a longer participation catch-up and look-back over validators and
committees, a larger `recovery` a later protected reader, a small
`budget` a short outage, and larger heal points and latencies weaker claims. Larger
look-aheads `ahead` and `committeeAhead` charge participation with later faults,
a stronger premise. Any `η` is
realizable (`outage_witness`); the reviewer reads these as numbers.

### Committees (`participationRole`) and signing roles (`act`)

A protocol may count participation inside a committee instead of the whole
population. It declares this with a public field of `Protocol`, which reads
no state, fault or awake profile and depends only on the public delay and
population size:

- `participationRole t : Option Role`: the role whose actual selection is the
  population observed at time `t` (`none`, the default: every validator). A
  shape sets it from `Skeleton.participationKind`: kind `k` observes
  `.duty (slotOf t) k`, the committee of the observation's slot.
  `TimeGrid.slotOf` is floor division by the positive slot length, clamped to
  zero for negative times, so it reads the whole observation slot; `slotAt?`
  instead recognizes exact boundaries after subtracting a duty's phase, so a
  duty whose phase crosses a slot boundary need not execute in its own
  labelled slot.

`act` returns each candidate with the role to sign it in, which may differ
from the duty's role. The engine signs a candidate only if the node's key is
selected for both roles (`Run.signedCandidate`). Goldilocks uses this to sign a
queued head vote in the role of its own slot whenever it is released. A shape
sets the role through `ChainShape.candidateRole` (`none`: the duty's role).

`sysExternal` exports the PKI and the complete role selection, fixed before
execution; `External.selected` is the selection of `participationRole t`
(every validator for `none`). A later fault charge reads the committee
selected for the observation slot; it does not select again. `System.Sleepy` and
`System.Healthy` read the selection at the observation time (§"The regimes, as
formulas"). `System.Outage` also reads it in its look-back committee clause: η-sleepy participation
inside each nonempty committee selected in the look-back, with its own
look-ahead; it is vacuous at empty selections, and the population clause stays
a separate premise. Honest code is given its own role membership at `init`, and
a check of other keys' membership proofs (`Membership.check`).

That the declared committee is the one whose votes the protocol counts is the
instance's proof obligation: the public query does not establish it, and
signature mechanics stay out of the problem definition.

**The committee is a premise, and the protocol names it.** Every regime assumes the fault or participation bound
inside every nonempty participation committee it covers (`EnvPoint.CommitteeHealthyOn`,
`EnvPoint.CommitteeSleepyOn`), and no regime requires more than one member. Other signing committees, such as the ePBS
payload committee, carry no such premise. If a one-member committee is selected in `[max GST 0, horizon]`, Healthy (with
`βK ≤ 1`) assumes that member honest through the horizon. Sleepy (with `0 ≤ θ`) assumes such a member ready, and honest
through the look-ahead, at every time it is selected. So a small committee is a trusted-party assumption that the
fractions `θ`, `β` and `OptimalFaultTolerance` do not show. The Goldilocks headline holds at every `VoteBinding`, whose
selections are nonempty when there is a validator (`VoteBinding.committeeSize_pos`), and the ePBS headline at every
`0 < headSeats` (`EpbsParams.headSeats_pos`), one member included. Read the committee size next to the fractions.

### The progress slot

Leader-based progress ("an honest ready proposer in every `k` slots") cannot
be stated over the environment alone, so L0 keeps it abstract:

```lean
structure Progress (S : System V) (Prog : Type) extends External S where
  holds  : Prog → Time → Time → Time → (p : EnvPoint V) → Ext p.env → Prop  -- π c start stop
  mono   : s ≤ s' → e' ≤ e → holds π c s e p x → holds π c s' e' p x
  shrink : b ≤ p.horizon → holds π c s e p x → holds π c s e {p with horizon := b} x
  submit_irrel : holds π c s e p x → holds π c s e {p with submit := σ} x
```

By typing, `holds` reads only the environment point and the run's external
data (`External`: in the model, the PKI and the selection). It cannot read
the protocol's behaviour, and by `submit_irrel` it cannot read the
transaction submissions either: progress is about participation, never about
which transactions arrive. (Otherwise "every submission is `42`" would be a
legal requirement, and a constant ledger `[42]` that censors everything else
would pass: `censoring_progress_rejected`.)

In the model, `sysExternal` exports the PKI and the complete role selection
(§"Committees"). No equality of execution validity or progress across awake
profiles is required.

The slot is checked, within limits:

- `Adequate.covers` transports it to the covering run.
- `Realizable` requires it to hold on every witness, and, at some index
  chosen before `ΔAC`, on the stress witness with many honest
  validators asleep. A reader that
  never holds fails `CorrectProtocol` (`false_progress_not_correct`); a requirement of
  near-full participation at every index fails the stress witness.
- In L2, the shape obligations also ask every provided output to have an index whose
  requirement tolerates a bad (faulty or not ready) proposer slot in every
  window (`ProgressTolerant`, below). "An honest ready proposer in *every*
  slot" (`recur ⟨single, 1⟩`) is rejected (`recur_single_one_not_tolerant`).
  Beyond that, the reviewer reads the gap as a number.

In L2 the slot is `ProgressReq` (`ConsensusLean/Spec/Blocks/Progress.lean`):

- `.recur ⟨pattern, gap⟩`: `PatternRecurrence`. Every window
  `(t, t + gap·slot]` from `max start 0` whose whole pattern ends by `stop`
  and by the horizon contains a start slot at which every offset's selected
  proposer is honest and ready.
- `.notReadyAtMost m`: `NotReadyOn`, at most `m` validators not ready at
  each time in the window.

`ProgressReq.Fits` requires a recurrence to sit on a skeleton with one
proposer per slot (`.sized 1`). Otherwise an all-proposer selection would
include a faulty key (`allProposers_unfit`, `allProposers_no_witness`).
`ProgressTolerant O K` asks every provided output of schema `O` to have, for every
`N`, an index whose requirement (`ProgressReq.Tolerates N`) tolerates `N`
validators not ready and a bad proposer slot in every window:

- `.recur ρ`: the slack `span + 2 ≤ gap` (`Recurrence.BadSlotSlack`). With
  a bad slot every `span + 2` slots, every window holds a bad slot and a
  start slot whose whole pattern is good (`patternRecurrence_of_periodic`).
  The witnesses' good proposer stays awake, so `N` does not matter.
- `.notReadyAtMost m`: `N ≤ m`. Tendermint's requirement is not slot-based:
  it bounds the validators not ready, not who leads. Its tolerant indices
  (`m ≥ n`) hold on every point, so they hold when every round-robin leader
  is faulty or asleep; the bad-slot requirement asks nothing more of it
  (`BadProposerEvery` is `True` there). Whether a round-robin protocol is
  live under such a requirement is the protocol's proof (Scope).

The sleepy stress witness needs the first half
(`notReadyAtMost_one_not_tolerant`). The second half is witnessed
semantically: `regimes_realizable` also gives
`RealizableActive.badProposer`, for every provided output, at a tolerant
index, a healthy witness from every GST under a selection where faulty key
`0` proposes one slot in every `span + 2`; every window of the requirement
holds a faulty proposer slot (`BadProposerEvery`), and progress and an active
liveness claim still hold. Gaps without slack at every index are rejected
(`recur_noSlack_not_tolerant`; `recur_single_one_bad_slots` shows why:
`recur ⟨single, 1⟩` fails once every slot has a faulty proposer).

### What an instance supplies

1. A **schema** `OutputSchema`: which outputs serve the `available`,
   `stable` and `final` capabilities (aliasing allowed; see Scope). It must
   satisfy `Serves`: a final output, or an available one.
2. A **contract** `Contract Prog`: a nonempty index type `Idx`, `params :
   Params Idx` and `progress : Capability → Idx → Prog`.
3. For a shape protocol, a **shape family** `F`: a skeleton (grid, proposer,
   poll and committee selections, participation kind, phases) and a state
   machine (with an optional per-candidate signing role).

It supplies no premise, regime, escape, network condition, hash, decoder,
author, schedule or evidence collector.

### What L0 checks and what L1 proves

`CorrectProtocol S X K` is **the** definition for the systems of the model,
`S = sysOf O (compiled F) V`. For an arbitrary L0 system it is a property of
an abstraction that L0 trusts. L0 alone checks the property table, the
regimes, the network rule, the numbers' range, adequacy (coverage of every
environment and GST, prefix closure) and realizability. `Adequate` and
`Realizable` exclude the vacuous forms: `Valid = ∅`, `Excuse = True`, a
progress requirement that is false, never met or met only near full
participation, a log under which no regime holds, and validity without runs
at a late GST or without silent runs.

L0 cannot check that the system is a real distributed protocol. Example: an
**oracle system** with `Valid = True`, no sends, `Excuse = False`,
`convicts = False`, and every node reading all transactions submitted to an
awake honest node by `t − ΔAC`, ordered by submission time. It computes its
reads from ground truth that no node has, yet it can meet every L0
condition. Likewise a
system whose `Valid` contains only eager, Byzantine-free runs passes
`Adequate`. What rules these out is what `sysOf` fixes, proved once in L1
for every protocol:

- **`Valid` is every adversarial execution**: Byzantine signers (any
  signature with their own keys), every schedule, relay and hash within the
  execution conditions.
- **Reads are local**: each output is computed by honest code from its own
  view (the engine's state machine), not from the environment.
- **The log is the real communication.** `sysOf`'s `log` is the engine's
  releases, deliveries and inboxes (`sysOf_log_faithful`,
  `sysOf_delivers_iff`). On execution-valid runs, for honest recipients
  and deadlines within the horizon, L0 `Held` agrees with engine `Run.Served`;
  honest wakes in `(0, horizon]` correspond to restarts
  (`Run.held_iff_served`). Faulty nodes have no wake/restart correspondence. **Boundary:** this
  shows that the log cannot invent sends or receipts, and that L0 delivery
  is the engine's delivery. It does not show that handlers retain or use
  delivered data (that is the protocol's behaviour, judged by the claims).
- **The excuse is an observed hash collision only.**
- **Convictions are evidence-only slashing**: `convicts` reads the evidence,
  the PKI and the protocol's `conflicts` rule.
- **The external data are external.** `sysExternal` gives the PKI (`Fin n ≃
  V`) and the selection, fixed before execution. `Admits` is the protocol's
  `SelSpec`. Honest code never sees the selection, the PKI, the honest set,
  the GST, the awake profile or the hash. L0 only knows the type of the
  external data, so this has to be proved at L1.

L1 also proves `Adequate` once (`sysOf_adequate`, from `canonical_run_from`
for every GST, including silent runs, and from `Run.truncate` for prefixes),
and non-framing from an idle slashing guard (`sysOf_nonFraming`: on a system whose valid runs
satisfy `Run.GuardIdle`, which `ShapeObligations` requires as `GuardIdleAlways`).

## Reading order: the trusted files

To know what `ShapeObligations F K` (or `CorrectProtocol`) means, read every file below, in this order.
The generated library root only collects imports.

<!-- spec-files -->

1. `ConsensusLean/Init.lean`: The curated imports every module elaborates under (`Mathlib.Init`, `Mathlib.Tactic.Common`); no declarations.
2. `ConsensusLean/Spec/Problem/Basic.lean`: L0 vocabulary: capabilities, output schemas, environments and points, traces, communication logs and systems.
3. `ConsensusLean/Spec/Problem/Network.lean`: Delivery and holding (`Held`, `TxHeld`), partial synchrony, synchrony up to a cut, outage networks and eager logs.
4. `ConsensusLean/Spec/Problem/Properties.lean`: Trace claims: agreement, monotonicity, ready-reader safety, nesting, transaction liveness, resilience and local accountability.
5. `ConsensusLean/Spec/Problem/Regimes.lean`: `Params`, `Contract`, admissible numbers, the external run data `External` and its selected population, sleepy/healthy/outage regimes (with the outage's look-back committee clause over the external selection) and the `cDur`, `heal`, `ready`, `lat` accessors.
6. `ConsensusLean/Spec/Problem/CorrectProtocol.lean`: Progress readers, the property table (`Behaviour`), system adequacy, active claims and witnesses, `Realizable`, and `CorrectProtocol`.
7. `ConsensusLean/Spec/Problem/Profile.lean`: Profiles (`ebbAndFlow`, `bft`, `available`) and `Profile.Matches`, the exact capability set of a schema.
8. `ConsensusLean/Spec/Model/Objects.lean`: Authenticated wire objects, carried-object closure, signers, items and decidable equality.
9. `ConsensusLean/Spec/Model/Protocol.lean`: Public parameters, closed selections, protocol interfaces (including the signing role that `act` gives each candidate and the observed participation role `participationRole`), selection admissibility and families.
10. `ConsensusLean/Spec/Model/Run.lean`: Events and their order, runs, the objects a node accepts (`Run.accepts`, `Run.events`), engine state (initialized with the own role membership), signing (checks duty-role and candidate-role membership, then signs in the candidate role), releases (without slashing protection), inboxes, views, the slashing-protection predicate `protects` and local reads.
11. `ConsensusLean/Spec/Model/Conditions.lean`: Forged signatures (`Run.Forged`, `Run.Forgery`), valid selections, the rules of a run (`StructuralValid`: schedule, sleep and selection), and the engine communication log.
12. `ConsensusLean/Spec/Model/Guard.lean`: The candidates slashing protection would refuse at an event (`Run.guardRefusalsAt`), in the engine's release order, and `Run.GuardIdle`, that there are none.
13. `ConsensusLean/Spec/Model/System.lean`: Evidence-based conviction, observed hash collisions, `ExecutionValid` (the rules of a run and no forgery, on which the proofs work), `sysOf`, and external PKI/selection data with the observed participating population (`sysExternal`).
14. `ConsensusLean/Spec/Model/Served.lean`: Engine holding at a deadline (`Run.Served`), used by the `HeldIffServed` review statement.
15. `ConsensusLean/Spec/Blocks/TimeGrid.lean`: Slots, their lengths and times, in plain time units.
16. `ConsensusLean/Spec/Blocks/Progress.lean`: Patterns, recurrence windows, `ProgressReq`, `PatternRecurrence` and `NotReadyOn`.
17. `ConsensusLean/Spec/Model/Leaders.lean`: The slot leaders of a protocol family (`Leaders`: a slot grid, each slot's proposing role and the committee the regimes watch) and the progress reader they give.
18. `ConsensusLean/Spec/Correct.lean`: **The definition the headlines use**, on single runs: the regimes, the guarantees in three groups (`AlwaysCorrect`, `SleepyCorrect`, `HealthyCorrect`) and `CutShort`.
19. `ConsensusLean/Spec/Occurs.lean`: `Occurs`: the regimes hold on runs without a forgery or a collision, with static and growing faults and with a claim at stake.
20. `ConsensusLean/ProtocolBlocks/Spec/Blocks.lean`: The block format that slot-based protocols share: headers, chains with explicit roots and digests, the encoding of transactions, and `ledgerOf`, the decoded inputs with first occurrences retained (`List.eraseDups`).
21. `ConsensusLean/ProtocolBlocks/Spec/Roles.lean`: Signing roles and duties (`ShapeRole`, `ShapeDuty`) that Goldilocks and the chain shapes share, and their wire objects.
22. `ConsensusLean/Spec/Shape/Chains.lean`: Rules for output chains: linkage, increasing positions and provenance.
23. `ConsensusLean/Spec/Shape/Shape.lean`: Skeletons (with the participation kind), proposal provenance, `ChainShape` (with the candidate-role override) and `ChainShapeFamily`.
24. `ConsensusLean/Spec/Shape/Compile.lean`: The compilation of skeleton duties and shape state machines to model protocols (`compiled`), including the candidate and participation roles.
25. `ConsensusLean/Spec/Shape/Run.lean`: Compiled systems (`Sys`), chain traces, output validity, proposal liveness and `shapeProgress`.
26. `ConsensusLean/Spec/Shape/Claims.lean`: The chain-level safety, liveness, accountability and resilience claims (`ShapeClaims`).
27. `ConsensusLean/Spec/Shape/ProgressFit.lean`: `ProgressFits` and `ProgressTolerant`: one proposer per recurrence slot and bad-slot/participation tolerance.
28. `ConsensusLean/Spec/Shape/Active.lean`: Progress activity, `BadProposerEvery`, and `RealizableActive`, including its bad-proposer witness.
29. `ConsensusLean/Spec/Shape/Obligations.lean`: The obligations premise `ShapeObligations`: protocol claims, admissible numbers, service, progress fit and tolerance; its profile-labelled form `ShapeObligationsAs`.
30. `ConsensusLean/Spec/Shape/OnRuns.lean`: The obligations on a class of runs (`ShapeClaimsOnAt`, `ShapeObligationsOn`, `ShapeObligationsOnAs`): each claim restricted to the runs whose point satisfies a predicate, at constant faults the static adversary.
31. `ConsensusLean/Statements/Review.lean`: The five review statements as `Prop` definitions: `ObligationsSufficient`, `ObligationsSufficientOn`, `RegimesRealizable`, `LogFaithful`, `HeldIffServed`.

<!-- /spec-files -->

## Why the meaning is fixed below the protocol

- **Fixed regimes, numbers only.** No premise language: the instance picks
  numbers in the admissible range and a progress requirement in the closed
  `ProgressReq`.
- **Closed selection and identity.** Keys are `Fin n`. The run's PKI is a
  bijection `Fin n ≃ V`. The selection is run data, admissible for the
  protocol's closed `SelSpec`.
- **Credentials.** A node discards an arriving object if any signature in it
  is by a key not selected for its role (`Run.accepts`), so everything it holds
  is signed by selected keys, faulty signers included (`Run.selected_of_observed`).
  The node's check of a membership proof passes exactly the proofs of
  selected signers (`Run.membership`).
  Signatures bind their role.
- **No slashing protection in the engine.** The engine releases whatever
  honest code signs, once the node has seen everything it carries. Non-framing is the protocol's obligation
  (`GuardIdleAlways` in `ShapeObligations`): on every valid run no candidate
  conflicts with itself or with an own-signed object its node has seen
  (`Run.GuardIdle`). With it, `honestNeverSlashed` and non-framing follow,
  because `seen` survives restarts. A protocol whose `conflicts` is always
  true cannot meet both the obligation and the claims (`conflictsTrue_rejected`).
- **Engine-written payload.** Every proposal's `input := encodeTxs mempool`.
  Reads are `ledgerOf` of the output chains.
- **Closed `ProposalRole` and poll mode.** Provenance accepts a header only
  if it was signed as the proposer of its position or in the poll role.
  `pollSel := .fixed ∅` disables polling.
- **No hooks.** There is no protocol-supplied author, decoder, schedule,
  hash, premise or evidence collector. The only rule is `conflicts`, and the
  only excuse is an observed hash collision.

## Adversary model

The adversary is all-knowing, and its set of compromised validators grows:
`EnvPoint.faultyAt t` (and `Run.faultyAt`) is monotone in `t`. A compromise is
immediate and permanent, and the adversary then holds the validator's ordinary
key. It signs anything with it, including objects that claim an earlier slot or
role, because the claimed slot is not the signing time. No forward-secure keys
and no corruption delay are modelled. A validator in `faultyAt t` is faulty for
every event stamped `t`, and a compromise changes no earlier event. From its
compromise on, a node has no engine events: what it does is adversarial
injection. Two things bind it: a signature of a validator honest at the delivery
time is a forgery unless that validator had released the object (`Run.Forged`),
and nodes discard what unselected keys sign (`Run.accepts`). An honest release keeps its
provenance, and a release or a submission stays owed by the network, after its
sender or recipient is compromised. A read made while honest stays protected
after its reader is compromised. The scheduler chooses the events, relay and
hash within the execution conditions. Since every lawful trace is quantified,
adaptive scheduling and corruption are covered. A probabilistic or
computational adversary is not modelled. A constant `faultyAt` is the static
adversary (`EnvPoint.ConstantFaults`).

Every participation budget is today's static count evaluated on the view
retained through the count's consumption horizon (`EnvPoint.retain`,
`EnvPoint.lookAhead`). Participation at `t` is charged with the faults of
`t + ahead·ΔAC`, and validators compromised by then do not count as support.
Outage committee participation at `t` is charged at `t + committeeAhead·ΔAC`,
independently of the committee's selection time in the look-back; all charge
times are clamped to the horizon. The healthy
budget is the bound at the horizon, which by monotonicity is the bound at every
time. A recurrence's good proposer stays honest `hold·ΔAC` after its slot. A
larger window is a stronger premise.

**Certified scope.** The generic statements and the Goldilocks endpoint and
headline (`MeetsObligations`, `GoldilocksCorrect`) are certified for growing
faults.

## Model-adequacy bindings (generic, read once)

- **PKI:** one key per validator, known to all.
- **Membership proofs:** the proof of a selected signer always passes a node's
  check, and nothing else does. This is part of the run (`Run.membership`), not
  a premise, so no statement covers its failure.
- **Signatures** bind key, role, content and the ordered list of carried objects. A delivered object whose signer is
  still honest is a forgery unless that signer released the same object earlier, attachments included (`Run.Forged`
  compares whole objects). The certified guarantees on single runs assume no unforgeability: each names the forgery
  that lifts it. `MeetsObligations` is about runs without a forgery.
- **Selection:** a node can tell exactly whether a signer was selected for the role it signs in (`Run.accepts`). No
  statement covers a failure of this check.
- **Delivery:** the network rule above, for honest releases, including
  honest re-releases of adversarial objects, and for transactions (inboxes
  survive restarts).
- **Attachments:** when the network rule owes a delivery, its one deadline covers the whole object, whatever it
  carries; neither size nor count is bounded (`Obj.carried`, `CommLog.Delivers`). An ePBS node's votes, builder envelopes and
  FG attestations carry nothing; its proposals carry exactly the parent's binding envelope (for a FULL binding), the
  objects of their attestations, the external bid and the HEAD votes their payment evidence names (`Wire.carried` in
  `Instances/EpbsGoldilocks/Spec/Family.lean`). The block-forwarding wrappers of both
  protocols nest the sender's own wrapper of the parent, back to the child of genesis (`queueAccepted` in that file and
  in `Instances/Goldilocks/Spec/Engine/Node.lean`).
- **Raw arrivals:** each delivery enters the protocol's total `process` handler
  and the communication log, whatever the recipient holds and regardless of consensus
  admission. Buffering and retries belong to the protocol; `seen` is durable
  evidence, not a retry queue. Goldilocks processes carried parent chains in the same arrival and
  proves acceptance separately from receipt.
- **ΔAC known; unit ticks:** honest code knows `n` and `ΔAC`. Every awake honest
  node ticks at every integer time.
- **Order within one time:** restarts, then ticks, then deliveries. What
  arrives at a deadline is processed at the delivery (whose duties and gossip
  leave at that time) and read by a tick at the next tick. Restarts happen
  exactly at positive, in-horizon wakes of nodes honest at the wake.
- **Collision resistance** of the deployed hash on real items.

Per instance, the reviewer binds three things: the outputs are what users
read, `conflicts` is the slashing rule the chain enforces, and the numbers
are the intended ones.

## Scope

- **`stable := finalized` (Gasper-style) is not good.**
  Stable must be sleepy-live (`Behaviour.sleepyLive`). A schema that aliases
  stable to final is good only if its final output is live under sleepy
  participation (`stable_alias_final_sleepy_live`). Aliasing stable to
  available is allowed (Goldilocks).
- **Non-accountable BFT is out of scope**. Final accountability is
  mandatory, for fraction `α ≥ β` (standard ⅓), in every environment.
- **One GST and one outage per run: partially closed.** The prefix forms
  (`CorrectProtocol.sleepySafe_prefix`, `healedSafe_prefix`, `outage_prefix`) make the
  past safe before any later asynchrony. A run after an outage is a run with
  GST `b₁`. Runs with several GSTs or outages, judged as a whole, are out of
  scope.
- **Healthy means full participation.** Every
  honest validator is awake throughout from `max g 0`, with fewer than `β·n`
  faulty. A rotating ⅔ is not healthy (`healthy_rotating_sleeper`), nor is a
  fixed ⅔ with one honest sleeper (`healthy_needs_full_participation`).
  Liveness with honest validators asleep is asked by the sleepy regime and
  its stress witness.
- Growing compromise without delay, recovery or forward-secure keys; equal weights, one delay bound known to
  the protocol (`ΔAC`), no probabilistic protocols, no
  proof of work, no non-validator readers, no responsiveness claim.
- No transaction validity, fees, capacity or chain-quality bounds. Liveness
  is bounded-latency.
- No public schedules: one proposer `SelSpec` for every slot, chosen
  adversarially. Round-robin and RANDAO duties are worst-case `.sized 1`,
  with a recurrence requirement.
- Committees are public selections. A protocol may declare a participation
  role, a `.fixed` or `.sized` selection per slot, and the outage regime's
  look-back committee clause is relative to it (§"Committees"). The sleepy and healthy
  regimes keep their population-wide bounds and also constrain the selected committees
  (`CommitteeSleepyOn`, `CommitteeHealthyOn`). Gasper's partitioned selection is deferred.
- Phases are offsets in plain time units (`Skeleton.phase`). For `pollSel := .fixed univ`, poll provenance
  accepts any validator's header.
- `notReadyAtMost m` (Tendermint's contract, a placeholder) is a pointwise
  bound: the non-ready set may change over time, so it does not by itself put
  a ready honest round-robin leader within `m + 1` rounds (a schedule can sleep
  exactly the current leader through its round while staying within `m`). A
  round-robin proof needs a temporal leader-opportunity argument or a revised
  requirement: protocol work, not part of the definition.
- The collision escape is run-wide. Accountability compares two reads in one
  run.
- The network-level "knowledge of equivocation" service is not modelled (see
  the network section).
- Liveness premises must tolerate a bad proposer slot in every window:
  `ProgressTolerant` asks `span + 2 ≤ gap` at some
  index of every provided output, witnessed by `RealizableActive.badProposer`.
  Beyond that, the gap is read as a number. The check is in L2 (L0 has no
  proposers): an L0 `CorrectProtocol` system with abstract progress is not bound by it.

## Instances (`ConsensusLean/Instances/`)

### Goldilocks

The Goldilocks obligations endpoint is `Instances/Goldilocks/Statements/Obligations` (trusted surface,
protected snapshot), stated over the Spec it reaches. The direct protocol, which the headlines use, is
`Instances/Goldilocks/Family.lean` over the node in `Instances/Goldilocks/Spec/`, whose engine side is
`Spec/Engine/{VoteBinding,Wire,Adapter,Node}.lean`. The same node also has a chain-shape wrapper,
`NodeAsChainShape.lean` and `AsChainShape.lean`; of the certified statements, only the endpoint reads it. The
other milestone statements, and the Spec vocabulary only they use (traces, run premises, frame laws, the AC
requirements, the node's tick steps), are proved lemmas in the untrusted `Instances/Goldilocks/Milestones/`.
A reviewer goes from a claim to its proof in four steps: the node in
[`goldilocks-claims.tex`](../specs/goldilocks/tex/goldilocks-claims.tex), whose §"Lean status" names its Lean statement
and status; the statement; its row and modelling notes in
[`docs/goldilocks-mapping.md`](goldilocks-mapping.md), whose §"Review path" lists the statements
with their nodes; and the milestone proof `Proofs/<M>/Main.lean`, which `Solution.lean` (the endpoint) or
`ConsensusLeanTest/MilestoneAxioms.lean` (the other milestones) cites. The concrete
obligations endpoint (`Statements/Obligations`) is proved through the refinement; the other milestones
are proved directly over their own models (FG chains, AC states, the node and its runs). Milestone status: `docs/roadmap.md`.
The family is `goldilocks S` at the setup's vote binding (population-wide votes, or votes by a per-slot committee);
`goldilocks {S with vote := stock}` is its population binding, the specification's protocol
(`docs/decisions.md` §"Committee modelling").

## Shape examples (`ConsensusLean/Examples/Shape/`): Bft, Streamlet and Tendermint

These are demonstrations of `Shape`, not protocol instances, and are not on the trusted surface: no
Challenge statement reaches them.

`ConsensusLean/Examples/Shape/Bft.lean` supplies the common final-only schema `bftCore`, affine bounds
and `bftContract`: index `k : ℕ+`, standard thresholds, catch-up, heal point
`max g 0 + (catchUp + 1 + heal k)·ΔAC`, and latency `latency k` in ΔAC-coefficients.
Outage numbers are unused because there is no stable output.

`ConsensusLean/Examples/Shape/Streamlet.lean` gives `2·ΔAC` slots, one proposer per slot, polling disabled,
and all-validator votes at offset `ΔAC`. Progress is five consecutive honest ready proposers
in every window of `k` slots (`Pattern.range 5`); gap 6 supplies the tolerant index.

`ConsensusLean/Examples/Shape/Tendermint.lean` gives a poll shape, no slot proposals or committee kinds,
and all-validator polling at every unit tick. Height is in `pos`, round in `info`; round-robin
leadership is computed locally. A locked value is re-proposed by carrying its signed header.
Progress is the pointwise `notReadyAtMost m` placeholder described in Scope.
These are values and fit/tolerance proofs, with no concrete protocol proofs.
