# Design rationale

This file gives the reasons behind the design choices of the model and of the repository, and states only the
rules that hold now. The per-statement detail is in the mapping (`docs/goldilocks-mapping.md`) and the per-check
detail in `TRUST.md`.

## Finite healing windows pin maximum height and top status

The generic healing milestone's `FrameWindow` pins `hmax = M`, the equivalence
`hmax = hj + 1 ↔ isTop`, and `J` whenever `isTop` holds. It does not pin the
head-height floor or exclude contests from the top case. The frame key is
`frameKey = 2 * hmax + [hmax = hj + 1]`.

This is a milestone restatement, not an equivalence of the old and new premises.
It excludes mixed contest(h)/gap(h+1) windows and top contest windows with varying
`J`, while admitting same-maximum, common-`J` clean/contest toggles. Four keys
suffice for the arithmetic, and the remaining rounds over them are 2, 1, 1, 0
(`riseRounds`): when the height below the maximum is justified, a proposal
already has the maximum height, so one round less remains.
The heal margin follows the four-attempt real-time reset bound (§"Contract numbers").

The reason is that constant floor and clean-root kind alone do not keep a
proposal's viable branch fixed across a contest-to-gap transition. The replacement
window records the maximum height and the justification-root information needed
by the report-follow proof. Each replacement supplier must be proved or explicitly
listed as open; a changed premise is not evidence for its supplier. This restatement
is adopted together with the P-U run and frame rules, not independently on the
stock run. The review statement is unchanged.

The proposal-height obligation requires the pre-proposal maximum minus one to
bound the returned proposal height, and the pre-proposal justification height
to be strictly smaller than that height. Report membership keeps its tree
condition and uses ancestry from the accepted finalization `F`, the frame's only
root. The protocol reference is `specs/goldilocks/tex/shared/fg.tex`, §Finality
caches and frame: the viability test, descendant guard, and `fg_to_ac` frame.

## Correctness and the review statements

- **A correct protocol is a fixed property table.** `Spec/Correct` defines a correct protocol
  as a fixed set of guarantees, each with a fixed regime; an instance supplies its numbers, its
  leaders and the function `txs`, which a reader has to check.
  The precise protocol properties live in the instance's statements. Reason: a reviewer reads one definition for
  every protocol, and an instance cannot tailor what "correct" means to what it can prove.
- **The headlines are stated on single runs**, in three groups by what each guarantee assumes: always, sleepy and
  healthy (`Spec/Correct.lean`); `Spec/Occurs.lean` says that the assumptions can be met. The system-level
  `CorrectProtocol` is the form the generic statements and the regime proofs use; for leaders that name the protocol's
  own committee, which both instances do by definition, its table gives the sleepy and healthy guarantees
  (`Lemmas/Model/OneRun.lean`). Reason: a reader of a headline need not read an abstract system, its progress reader or
  its adequacy, which every protocol of the model has.
- **Each guarantee names the failure of cryptography that lifts it.** A run is what follows the schedule, the sleep rules
  and an admissible selection; it may contain a forged signature or a hash collision. The guarantees on every run hold
  through both where they can: a forgery lifts non-framing only for the validator whose signature was forged, and only
  from then on. `CutShort` lets the other guarantees be applied to the part of a run before a failure.
  Reason: a premise that no signature is ever forged would hide what one forgery costs.
- **Nodes discard what unselected keys sign**, before the protocol sees it (`Run.accepts`), for every role, faulty
  signers included. A deployed node checks a public committee list or a proof of selection; the model takes the check to
  be exact. Reason: it is a rule for nodes, not a promise about the network, so no run is excluded by it.
  The cost: the object is discarded whole, so genuine objects in the same relay wrapper or block are lost with it. For
  Goldilocks this is about relay wrappers, since a Goldilocks block carries only its attestations and any other attached
  object refuses it (`decodeBlock`). An ePBS block also carries the HEAD votes that its payment evidence names, so one
  such vote by an unselected key loses the block.
- **Three layers.** L0 is the problem (what a correct protocol is), L1 the model (a generic execution engine), L2
  the shape (a protocol skeleton compiled to the model). The network is part of L0, as a communication log, and L1
  proves once that its log is faithful (`LogFaithful`), so no instance reproves delivery.
- **Names say which is correctness and which is the obligations.** `CorrectProtocol` (with its lemmas
  `CorrectProtocol.*`) is correctness; `ShapeObligations` (`Milestones/Shape/Obligations.lean`, field `.correct`) is the
  set of obligations a shape meets; the review statement `Review.ObligationsSufficient` says that meeting the
  obligations gives a correct protocol. The families are `Model.ProtocolFamily` and `Shape.ChainShapeFamily`.
- **The regimes' meaning.** Healthy means full participation with faults below the contract's β bound,
  and selected committees below βK. Liveness premises tolerate one bad proposer slot per window
  (`ProgressTolerant`). Sleepy stress asks for every awake bound `k ≥ 2` with `θ·(k + 1) < k`.
  Available and stable monotonicity are conditional, final monotonicity is unconditional. `available` may
  bind to `ac_confirmed`.
- **Profiles are checked labels, not property sets.** `Profile` names three standard capability sets:
  `ebbAndFlow` (final, stable, available), `bft` (final only) and `available` (available and stable).
  `Profile.Matches p O` fixes the provided capabilities exactly (not a lower bound, so an all-three protocol cannot
  be reviewed as BFT), compares capabilities only (the output type is not fixed and outputs may alias: Goldilocks
  serves available and stable by `confirmed`) and is not exhaustive (an available-only schema matches no profile
  and stays covered by `ShapeObligations` and `CorrectProtocol`). An endpoint states its profile with
  `ShapeObligationsAs p F K := p.Matches O ∧ ShapeObligations F K`; the Goldilocks endpoint `MeetsObligations` is
  `ShapeObligationsAs .ebbAndFlow`, a restatement of the unlabelled endpoint since its schema decides the label.
  `CorrectProtocol`, `Behaviour`, `Realizable` and `ObligationsSufficient` are unchanged, with one generic review
  statement: the table already selects its rows from the schema. So a BFT protocol keeps final monotonicity on
  every network, final accountability in every environment and healthy liveness, and an available protocol keeps
  for its available and stable outputs sleepy safety and liveness (`sleepySafe`, `sleepyLive`), outage
  persistence of the stable output (`persists`), healthy liveness (`healthyLive`) and healed safety (`healedSafe`):
  it need not be safe under asynchrony, but healed safety holds again after the GST, given healthy participation, the
  FG delay bound and proposer progress until the heal point. Reason: a
  reviewer sees the advertised capability set checked in the endpoint, while what is claimed of each capability
  stays one fixed table.
- **The ordinary regime witnesses are not gated by the provided outputs.** The `sleepy`, `healthy` and `outage`
  witnesses of `Realizable` and `RealizableActive` show that the regimes can occur and do not depend on which
  outputs are provided; they are asked at every capability and index. Only the sleepy stress witness and the
  bad-proposer witness are gated by the provided outputs. Reason: gating the ordinary witnesses by profile would
  drop non-vacuity obligations without adding a claim.
- **`stable := final` is not a correct choice**: stable must be sleepy-live.
- **The outage regime is η-sleepy, and its end acts as GST** for network delivery (`OutageNet` contains `PSync b₁`).
  An after-GST guarantee applies only if its other premises also hold: healthy participation and the FG delay bound
  (`System.Healthy`), and proposer progress.
- **Per-slot proposer selection in the skeleton.** `Skeleton.proposerSel : Slot → SelSpec n`, so that a shape can
  fix its schedule (`fun s => .fixed {p s}`) or leave the choice to the run (`fun _ => .sized 1`).
  `ProgressReq.Fits (.recur _)` is `∀ s, proposerSel s = .sized 1`: a recurrence fits only a run-chosen proposer. A
  `.fixed` schedule arm was rejected because the bad-proposer witness of `regimes_realizable` (`badSel`: a faulty
  proposer at the periodic slots `s % P = P − 1`) needs a schedule-side condition: under a round-robin schedule with
  period coprime to `P` those slots visit every validator, so the witness would need everyone faulty, and a
  constant schedule has no witness at all. With the per-slot condition `regimes_realizable` stays proved (its
  witnesses specialise the fitting hypothesis per slot). The Goldilocks skeleton uses `fun _ => .sized 1` with the
  run's proposer `runProposer`, so its `.recur` progress patterns fit.
- **A generic time grid.** `TimeGrid` supplies an absolute positive slot length, and the skeleton supplies duty
  offsets in time units. Neither depends on the network delay generically; each instance constructs them from its
  public parameters. The generic progress and realizability proofs need only a positive slot length, not scaling
  or divisibility by the delay.
- **Ordered duty batches.** A selected protocol duty returns an ordered list of candidates, each signed by its own
  key in the role that the duty returned with it (`act`; §"Committee modelling"). `releaseAll`
  checks each candidate against the holdings left by the successful earlier
  candidates; a rejection does not retry or reorder the batch. This permits a same-event parent-wrapper
  publication before the child that carries it. Shape `pollBatch` defaults to the optional poll as a zero-or-one
  list, and the other shape handlers likewise compile to zero-or-one lists. No network or realizability premise
  depends on it, and delivery clocks need no change: `lastClock_deliver` and `now_eq_lastClock` establish the
  receipt time from event order.
- **Own membership is known at `init` only.** `Protocol.init` and `ChainShape.init` receive the roles that the
  node holds. `Protocol.restart` receives only the own key, the state before the
  restart and the restart time; it returns the new state, and a restart keeps only what this function carries over.
  A chain shape writes it as `restore` of what `durable` kept. The selection is fixed before execution, so the
  membership given at `init` is the membership at every later restart: a protocol that needs it then carries it over.
  Goldilocks does so: `acRestart` carries `mayVote`.

## Network and delivery

- **The normal-delivery rule.** An honest send at `t` is held at `dl a` by every honest node awake throughout
  `[a, dl a]`, for every `a ≥ t`; a node that wakes at `u` gets the message by its deadline from `u`.
- **Half-open delivery.** `CommLog.PSync` and `SyncUntil` hold a message strictly before the bound: deadlines
  `max a g + ΔAC − 1` and `a + ΔAC − 1`, the paper's `[τ, max(τ, w) + Δ)`. So the
  Goldilocks transport has the protocol delay equal to the engine delay (`Δ_p = Δ_e`, `Setup.params`). The earlier inclusive form needed `Δ_p = Δ_e + 1`, whose extra unit only
  converted the inclusive engine endpoint to the strict node endpoint and budgeted no relay delay; half-open
  delivery makes it unnecessary.
  - `Realizable` and `RealizableActive` quantify over `ΔAC > 1`: at a delay of `1`, half-open
    delivery is same-time delivery, which no protocol-agnostic eager log meets. Behaviour still covers every
    delay `≥ 1`.
  - Direction: `Delivers` at `dl − 1` implies it at `dl`, so `PSync`, `SyncUntil` and `OutageNet` are strictly
    stronger premises than in the inclusive form, and with them `Sleepy`, `Healthy`, `Outage` and the prefix lemmas;
    every Behaviour row, and so `CorrectProtocol`, `ObligationsSufficient` and `MeetsObligations`, is weaker at each
    fixed delay (it covers the runs that deliver by `Δ − 1`). This is the paper's reading.
- **One delay bound, and slow messages.** `Env` and `Model.Public` carry one message bound, `ΔAC`. A protocol may
  mark a class of messages as slow (`Protocol.slow`, default none; `CommLog.slow` is filled only from it, by
  `Model.Run.log` and `Model.tagLog`). `Delivers` serves transactions and every message that is not slow within `ΔAC`.
  - Only `System.Healthy` owes slow messages, within `slowDelay·ΔAC` after both their sending and the GST
    (`SlowWithin`; a larger `Params.slowDelay` weakens the premise). Sleepy and Outage owe nothing for them: a weaker
    premise, stronger claims.
  - A protocol is given no independently supplied bound on slow messages, so its behaviour, its leaders and its
    committees cannot depend on one. A protocol with such a dependence is outside the model. A setup can still use a
    multiple of `ΔAC` that it computes itself, such as the one it advertises.
  - Goldilocks rows are the standalone attestations and the relay wrappers of attestations only. A mixed relay
    wrapper (attestations with a block or a vote) and the empty wrapper are delivered within `ΔAC`, so
    attestations bundled with a block reach the others within `ΔAC`.
    ePBS classifies the same way (`Wire.isFGAtt`): a signed FG attestation object, and an unsigned relay
    wrapper (`.forwarded`) whose nonempty contents are all signed FG attestation objects. Unlike Goldilocks, the
    class also covers attestation objects that carry something, which `ingest` does not handle.
- **The node-level attestation clause has no lower bound, and node premises assume `Δ ≤ Δ_F`.** `AttDeliveredBy`
  has no `τ₀ ≤ time k`: a processing of the attestation before its signing or admission counts. Reason: an honest
  node forwards an admitted attestation as the same object, and L0 counts an earlier receipt (`CommLog.Held`), so a
  node can hold it from before the admission and receive nothing after it; an attestation's processing is never
  refused and the pool keeps it, so an earlier processing is as good. Blocks and messages keep the lower bound: they
  are forwarded in fresh wrappers, and an earlier receipt of a block can be refused.
  - `SyncOn` carries `delta_le : Δ ≤ Δ_F` (claims §"Parameters" assumes `Δ_F ≥ Δ`): an attestation
    admitted from a block leaves in the block's relay wrapper, which is not a row and is served within
    `Δ`. So the node statements built on it (`SyncRun`, `GSTRun`, `SleepyRun`, `HealthyRun`, `HSShared`, the
    Persist, Run, Service and healing rows) cover only `Δ ≤ Δ_F`, the paper's range. No proof reads `delta_le`; the
    consumers of the clause read signings only.
  - L0 does not require the slow delay to be at least `Δ`. The full network transports (`PSync ⇒ GSTRun`,
    `SyncUntil ⇒ SyncBefore`, `PSync 0 ⇒ SyncRun`) are not stated; each would take `Δ ≤ Δ_F` as a hypothesis, and
    with the lower bound gone it would owe no signer provenance for attestations.
  - `MeetsObligations` needs no `Δ ≤ Δ_F`: `SyncOn` and `SyncRun` are outside the elaborated closure of
    `MeetsObligations` and of Solution.
  - Rejected: restricting the clause to signings (it drops the forwarding of admitted attestations) and a local
    `max Δ Δ_F` deadline for admissions (two attestation fields).
- **A delivery is an accepted arrival.** There is no delivery-readiness condition in `StructuralValid`: a delivery is an
  arrival that the node accepts (`Run.accepts`), into the total `process` handler and the log, independently of what the recipient holds and of consensus
  admission. Buffering and retries belong to the family; there is no engine buffer, no extra event kind and no
  replay of `seen`. So valid runs only increase, and Behaviour and the shape claims only strengthen. Do not infer
  monotonicity of `CorrectProtocol` for an
  arbitrary system from that inclusion alone: its witnesses are existential. The canonical runs still prove
  `Adequate`, `Realizable` and `RealizableActive` (including `regimes_realizable`), and prefix closure still
  uses truncation. Goldilocks's carried parent-chain processing needs no admission premise.
- **What an object carries guards its release.** The engine releases a candidate only when everything it carries is
  already in the closure of what the node has seen. There is no second release policy: a
  protocol with a release rule of its own applies it in `act` or `gossip`, before it hands the engine a candidate.
  This narrows the class of protocols and chain shapes, and so the four review statements that quantify
  over it (`ObligationsSufficient`, `RegimesRealizable`, `LogFaithful`, `HeldIffServed`).
  `LogFaithful` and `HeldIffServed` lose the field but no behaviour, since a protocol can filter its own candidates;
  the others lose the chain shapes whose rule reads the engine-written `input`, which a shape's own steps cannot see.
  Goldilocks and ePBS need no such rule. Goldilocks's child forwarding
  wrapper carries the complete same-origin parent wrapper, so the parent goes first; nesting the parent in the child
  does not satisfy the check. Accepted-parent and timely-processing conclusions are protocol proof obligations.
  - No FIFO channel or retry queue is assumed. The forwarding wrapper is itself a full-ancestry envelope
    (`queueAccepted`): it carries the node's own wrapper of the parent, recursively, so one delivery
    brings the accepted chain from genesis. The model has no size limit or bandwidth charge: the same delivery deadline
    (`CommLog.Delivers`) applies however long the chain is.
    Goldilocks receivers process the blocks oldest first (`specs/goldilocks/tex/shared/composition.tex` §"Model").
    The proved acceptance relay uses this (`received_forward_accepted_before_of_released_at`,
    `Lemmas/Growing/Simulation/Forward/Accepted`): without it, a child delivered before its parent is refused and
    need not be delivered again.
- **Release at the delivery's own time.** What a delivery makes a node emit, relay or acknowledge leaves at the
  delivery's time. A protocol has `deliverDuties : Time → List Duty` (default `[]`; a skeleton lists them as
  `deliverOrder`), and `Run.step` at `.deliver v o t` runs them on the processed node and then the gossip
  `releaseAll`, as an awake tick does; `releases v o t` holds at the delivery's time through `Run.SendsAt`, and
  the earlier release that `Run.Forged` asks for may be made at a delivery.
  - Reason: the protocol texts read an admission or a vote cast at a receipt as an instantaneous send ("the network
    relays each accepted object"; relay uses the acceptance time, also for an asleep receiver), the claims' proofs
    A1.2/C1.1 (`writer_pool`), A1.3 (`fastLock_same_slot`), A1.7 and the Sleepy invariant rely on it, and model
    runs showed that release at the next awake tick, or even one unit late, breaks R.1/S1 under a sleeping
    admitter, while delivery-time release had no violation. Persistence across sleep alone is not enough.
  - Rejected: weakening `SyncOn`/`SyncAC` to the sender's first awake time (the proofs cannot absorb it), a
    gossip-only release at deliveries (a vote cast at a receipt would still wait), and votes carrying their head
    block (a spec change for an engine defect).
  - The Goldilocks skeleton's delivery duty is one `.poll`, a drain: `fgDue` is false at every cut (set only by the
    tick's `pollPropose`), so a delivery emits at most the queued vote and the relay gossip, and
    `signed_only_in_ticks` stands.
  - `CommLog.EagerFrom.recv` is strict (`max t g < a`): the canonical schedule fixes the deliveries at `a` before
    the delivery-time releases at `a` exist, so those are served from `a + 1`. Every regime premise the witness runs
    serve (`PSync`, `SyncUntil`, `OutageNet`) is still implied (`EagerFrom.psync`).
- **Received payload objects are processed in preorder, except those of a refused block.** A delivery traverses
  the object closure, processing a canonical block before its carried attestations. Wrappers have no
  canonical node event, and nested wrappers do not hide their contents. A block that the node drops as of a future
  slot, or that the FG refuses, gets no handler for what it carries, and neither does a block-shaped object (a
  header item) that fails the wire checks (composition.tex §"Blocks": the check drops it with no effect); a later
  delivery can carry those objects again. Processing them anyway would only let the adversary reach a node through
  blocks it does not accept. Only a newly accepted block is relayed: a receipt of a block the node already holds is
  refused by the FG and is not forwarded (composition.tex §"Model"). A vote is forwarded, in a signed envelope
  stamped with its admission time, exactly when a call other than a restart newly inserts it into the pool; the
  restart forwards nothing (`SendOrAdmit`). A vote the restart drops is
  forwarded again when it is re-admitted, as a fresh admission. An attestation is forwarded, as an object of its own,
  exactly when the pool did not hold it before the delivery (`newAttestations`); the pool never drops one, so a node
  forwards each attestation in at most one delivery (`attestation_relayed_once`,
  `ConsensusLeanTest/Goldilocks/Refinement/AttestationForwarding`). In a healthy run that is enough: an attestation
  that one node receives is in the pool of every honest node within the slow delay, counted from the receipt or from GST
  if that is later (`received_attestation_reaches_healthy`, same file). The test reads the pool from before the delivery,
  since an accepted block's own call already puts its attestations there: against the current pool they would travel
  only inside the block, and a node that refuses the block might never get them. The attestations of an accepted block
  get actual attestation calls; its declared head votes are not objects and get no call. Block-before-payload preserves the block handler's
  priority (including any vote it emits); the later message handlers use the resulting state. The one-vote
  invariant applies to arbitrary same-time object lists, so one delivery poll still drains the emitted vote.
- **Finite observation coverage is separate from labelled action coverage.** `Trace.observationHorizon` defaults to
  `none` (the action-only horizon); `InHorizon` also admits a cut reaching a time covered by explicit finite
  metadata. Canonical traces set the engine horizon, clamp wakefulness to `[0, horizon]`, and stutter unlabelled at
  `horizon + 1`. Reason: action-only coverage could never supply the strictly later cut that `ready_read_cut_at`
  requires (a valid one-validator, `Δ = 2`, horizon-1 witness shows it). No engine premise, readiness condition,
  handler call, signing or duty is added; canonical labelled cuts stay bounded by the engine horizon,
  `SimulatesAt.covered` still covers actions only, and both component projections preserve observation metadata.
  Unlabelled padding alone is not a readiness repair.
- **Pre-outage synchrony cuts off recipient deadlines, not send times.** `SyncBefore` requires block delivery
  only when the recipient's protocol deadline, including its latest wake, is at most `b₀`. Pre-outage synchrony
  uses it instead of `SyncRun 0 (b₀ − Δ)`, which imposed obligations after arbitrary later wakes inside the
  outage. The cutoff is conservatively the protocol deadline itself: deadline `b₀` is covered, `b₀ + 1` is not.
  The strict processing bound and the send-time lower bound are kept. `SyncBefore` states block delivery only.

## Adversary growth

- **Faults grow by identity.** The single source of truth is a monotone set `faultyAt t` of compromised
  validators (L0 `EnvPoint`, L1 `Run`). Counts are derived. A non-decreasing count alone would admit a mobile
  adversary that keeps every extracted key while the count stays small. Every honesty test reads the time of its
  event: a validator in `faultyAt t` is faulty for every event stamped `t`. A constant set is the static adversary.
- **Ordinary keys, immediate compromise.** From its compromise on, the adversary holds the validator's signing key.
  It can sign objects that claim an earlier slot or role, since the claimed slot is not the signing time.
  `Run.Forged` concerns a signer honest at the delivery time. `Run.accepts` concerns every signer inside a
  delivery, faulty ones included.
  No forward security and no corruption delay are modelled. A delay would need corruption requests as well as
  effective compromise, and it does not stop old-key forgery once the key is extracted.
- **Charging at consumption.** An honest signature made at `t` and consumed at `d` could be counted twice if its
  signer were compromised in between and signed a conflicting object. Every participation budget is therefore the
  static count on the view retained through the consumption horizon (`EnvPoint.retain`, `lookAhead`): support at
  `t` counts only validators still honest then, against the faults of then. The windows are contract numbers.
  Larger windows are stronger premises, and the certified definition does not bound them. Nor does
  `Params.Admissible`, which only the older definition in `Milestones/System` uses.
- **Scopes.** A read made while honest stays protected after its reader is compromised: reader predicates are
  evaluated at each cut's time. A release, or a transaction submitted to a node honest and awake at the
  submission, stays owed by the network after its sender or recipient is compromised (persistent network
  ingress). Without that, a transaction whose only recipient is compromised before dissemination could never be
  served. A recipient is served while it is honest through the deadline. Non-framing protects a validator honest
  at `d` against the evidence nodes saw while honest by `d`. Past honesty does not prevent later conviction,
  because an extracted key can sign a conflicting object.
- **Goldilocks windows.** These numbers are the windows of the growing-fault proofs' counts, read off the
  constant-fault proofs' window audit. None is a service constant:
  - sleepy look-ahead `5`: support at the participation point `t_s + Δ` of a slot's votes is last counted by the
    slot's confirmation update at `t_s + 6Δ`, whose pool admits equivocating second votes;
  - outage population and committee look-aheads `5`: at each observation time `t`, support is honest through
    `min (t + 5Δ) horizon`. The committee may have been selected earlier in the look-back; its charge is still
    relative to `t`, so population and committee counts use the same retained view;
  - proposer hold `1`: a proposer compromised before the slot's votes are cast can split them with a smaller-root
    second proposal (fork choice breaks score ties by the smaller root). A voter whose frame holds both proposals
    at its vote check merges no declarations. All votes are cast by the tick at `t_s + Δ`.
  The healthy budget needs no window: it is the bound at the horizon, and claims through a time `b` need only the
  faults by `b` (prefix closure). Increasing a window, or adding a premise, after the
  statements land is a statement correction, raised with a counterexample.
- **The static adversary has no statement of its own.** Correctness is stated for growing faults, and constant faults
  are a special case. The regimes occur with constant faults too (`StaticFaults`, `Spec/Occurs`).
  Challenge certifies the Goldilocks headline under growing faults (`GoldilocksCorrect`,
  `Statements/Correct`), proved by `Instances/Goldilocks/Proofs/Growing/Obligations`.
  Each growing-fault milestone is a milestone of its own, `Instances/Goldilocks/Proofs/Growing/<M>`, entered
  through its `Main`.
- **Continuation is not part of correctness.** A hand-over after healing is a separate side property of one run:
  `Continues` (`ConsensusLean/Milestones/Continuation`, for any leaders and advert), stated for Goldilocks as
  `GoldilocksContinues` and for ePBS as `EpbsContinues` (`Milestones/Statements/Continuation` of each instance). A
  run healthy from GST up to a hand-over time `T` at or after the heal point is only sleepy afterwards, its
  corruption growing from below `β·n` to `⌊(n − 1)/2⌋`, with fewer than `α·n` convicted by any two honest views (the
  generic form of the slashable bound of `AvailableChain.FGSA.Run.WeakContinuationGrowthClaim`, archived at
  `79cdddc8`); its available and stable outputs stay safe and live. The slow messages are owed only up to `T`: the
  proofs of both protocols use none after it. It is a single run with growing faults, which covers that claim's two
  runs (a source prefix and every retained-set continuation of it); no seed is fixed, because the claims are the
  ready-reader safety and the transaction liveness of the healthy guarantees. It is an untrusted milestone statement:
  not trusted, not in the spec snapshots, not reached by Challenge, and not part of `GoldilocksCorrect` or
  `EpbsCorrect`. A hand-over at or after the horizon is the healthy regime, for any protocol
  (`Continues.of_healthy`). Before the horizon, both proofs start from the chain healed by `T`:
  - Goldilocks (`Instances/Goldilocks/Proofs/Growing/Continuation`) seeds a sleepy invariant there, whose reads give
    safety from the heal point and whose inclusion gives liveness for the deadlines after `T`; the healthy prefix gives
    the deadlines up to `T`.
  - ePBS (`Instances/EpbsGoldilocks/Proofs/Continuation`) has no second invariant. Its proofs of the sleepy regime take
    a start (`Start`, `SleepyFrom`): genesis, or an honest proposal that heals the run (`exists_start`).
- **The hand-over regime occurs for both protocols by one proof** (`HandoverOccurs.of_causal`): canonical runs in which,
  after `T`, one validator sleeps or a third are compromised. It needs one leader per slot, committees of one
  specification, and that nobody is slashable in a run where nobody signs outside the protocol.

## Contract numbers

- **Assumptions are minimal, guarantees may be loose.** Loose numbers are acceptable for the latency, healing-time
  and catch-up guarantees, never as a reason to strengthen an assumption. Progress recurrence is as weak as the
  proofs allow (no consecutive honest proposers), and the same premise-minimisation rule applies to every contract
  assumption. Generic correctness admits non-optimal fractions; Goldilocks pins the optimal ⅓ and ½.
- **Correctness and optimality are separate.** `Admissible` requires `0 ≤ θ < 1`, positive β and βK,
  and `β ≤ α ≤ 1`, with positive catch-up and budget. It neither orders β and βK nor caps βK at ½.
  `OptimalFaultTolerance` pins `θ = ½`, `β = ⅓`, `βK = ½`, leaving α unpinned; one θ governs both
  population and committee participation. The unused cover fraction is absent. `GoldilocksCorrect`
  conjoins correctness with optimality; generic correctness does not assume optimality.
- **Realizability follows the fractions.** `Params.Room` requires `θ·n < n − 2`,
  `1 < β·(n − 1)` and `1 < βK·(n − 1)`, over rationals. Admissibility permits such a population,
  so the realizability guard is not vacuous. Stress quantifies over every `k ≥ 2` with `θ·(k + 1) < k`,
  before choosing its index and delays; the two-node minimum retains distinct-node liveness activity.
  At the optimal fractions these are exactly the former population minimum five and awake bound two.
- **Fixed assumptions, then guarantees.** `ContractAssumptions` is fixed before any coefficient is chosen and is
  independent of the outer gap `X`; the coefficients (`contract_coefficients`) are closed formulas in `k`, `δ_t`,
  `fgSlots`, the signing and release gaps `G` and `R`, and `X`. The outage lag, budget, look-back and recovery
  delay are fixed numbers, not guarantees.
- **No ratio on the review surface.** `ContractAssumptions` takes the FG delay in slots, `fgSlots ≥ 2`. With signing and
  release gaps 0 the timeout bounds are `2·fgSlots ≤ δ_t` and `6 ≤ δ_t`. In general the two waits are bounded by `G` and `R`
  (`sign_liveness`, `release_liveness`), the timeout is `2·finalSlots ≤ δ_t` with
  `finalSlots = ⌈(4·fgSlots + R + G)/4⌉` (`ContractAssumptions.finalSlots`), and with deep sources on the depth
  meets `deep_final`. `goldilocksAdvert` sets `slowDelay := 4·fgSlots − 6`, so in healthy
  runs the FG attestations of a round arrive within `fgSlots` slots (the paper's `c_F ≤ fgSlots`).
- **All time numbers are `ΔAC`-coefficients**, the node and the engine delay alike (`Δ_p = Δ_e` under half-open
  delivery). Current values:
  - catch-up `12` (`contract_catchUp`): the proofs need `12ΔAC − 1`, since joining takes 8 delays and at most 4 pass
    since the last update. It is flat, not `k`-dependent. Outage participation has a separate, longer catch-up; readers
    keep this one.
  - latency (`contract_latency`) `4X + 6` for available and stable (independent of `fgSlots`),
    `4(X + 3·finalSlots) + 1` for final: the final latency covers the window of span `3·finalSlots` (`finalWindow`)
    and one delay. The post-heal proofs do not
    consume the row-timing components of their premise bundles, which is why the nonfinal latency does not read
    `fgSlots`; this is not a theorem that removes all row assumptions.
  - heal `catchUp + M_f` (`contract_heal`), with `M_f = healMargin = 24k + 20δ_t + 36X + 56 + 5G`
    (heal `272` at `k = 2, X = 1, δ_t = 6, G = 0`). It is the final
    route's heal bound on the key-dependent rise-round route at `λ = 2Δ` (the closed-form reset bound
    `ready + (healthyResetCoeff + 4k)·Δ + 5(d + GΔ)`, using `final_reset_bounds_within` at effective latency
    `d + GΔ`, which covers the four-attempt bound
    `(4k + 16(k + X) + 16(δ_t + X − 1) + 52)Δ + 4(d + GΔ)` of `Generic.exists_reset_within`, where `d`
    is the raw vote latency; the nonfinal route pays `4GΔ` on both sides. The floors count
    from a start `a` up to `k` slots before the reset, `ResetWithin`, so `a` is bounded without the `4k`. The test
    `Obligations.Test.Contract.heal_val` checks the identity
    `(24k + 20δ_t + 36X + 46)·Δ + 5λ + 5GΔ − 2 = healMargin·Δ − 2`),
    which gives a lower heal than the earlier five-window frame route; the untrusted reset coefficient
    `healthyResetCoeff = 16k + 16X + 16(δ_t + X) + 40` moves with it, and
    `M_f` also covers the nonfinal reset reserve for `δ_t ≥ 6` (`healthyMargin_ge_reset`, slack `4δ_t − 13 + 5G`). A
    smaller heal makes `healthyLive` and `healedSafe` hold from earlier and shortens `healedSafe`'s progress window,
    so both get stronger; `Admissible` does not bound the heal, and the generic realizability witnesses give
    `SafeActive` from every start, so realizability is unaffected.
  - arming lag `4k + 6`: the label before the outage label (`k + 1½` slots before `b₀`) is fully armed by `b₀`.
  - look-back `η = 8k + 6`: the length of the proof window, which starts at `t_{j₀ − k}` (the formation window of
    the arming lock) and ends at `t_{j₀ + k} + 6ΔAC`, the update of the last label whose votes can use the lock of
    `j₀` (`outage_window_numbers`); the horizon only shortens it. A longer look-back asks for more
    (`EnvPoint.SleepyIn.lookBack_mono`).
  - outage participation catch-up `max cDur (η·ΔAC − 1)`: `Ready c` requires awake time throughout
    `[max 0 (t − c − 1), t]`, so readiness covers the full look-back. The `1` is one time unit, not one delay.
    At the endpoint this catch-up is `(8k + 6)ΔAC − 1`, while readers and the other regimes keep `12ΔAC`.
  - recovery delay `9`: enough for the restored votes of the locked validators to bring the confirmed read back
    above the record.
  - outage budget `4k − 5`: the bound of the obligations proof. The lock window keeps an unpolluted label for gaps
    up to `(4k − 5)Δ` (`exists_unpolluted_label`), and the restored label stays within `j₀ + k`
    (`stop ≤ t_{j₀+k} + Δ`, one tick of slack, pure time arithmetic). A larger budget weakens `OutageTimes`, so
    `persists` is stronger; no other row reads it, and `budget_pos` holds (`4k − 5 ≥ 3`). `4k − 4` would break the
    restored-label bound: at `k = 2`, `Δ = 2`, start `11` (`j₀ = 0`) the bound is `18`; `4k − 5` gives stop `≤ 17`
    and `4k − 4` gives `19 > 18`. The earlier `4k − 6` came from the node-level phase-sensitive outage condition
    (V), which went with the node-level regime rows.
  - committee look-back `η·ΔAC`: the participation bound at `t` holds in every nonempty committee selected
    at `s ∈ [max 0 (t − η·ΔAC), t]`. This supplies the proof's slot committees at a common observation time,
    with a common ready set and fault charge. Reusing `η` avoids another parameter; the committees counted at the
    window end are selected at most `(4k + 10)ΔAC` earlier, but this is not used as a separate bound.
  - committee look-ahead `5` (`committeeAhead`): a slot committee's support at `t_s + ΔAC` is charged with the
    faults up to the slot's confirmation update at `t_s + 6ΔAC`, as for the sleepy look-ahead. The outage
    clause uses this same look-ahead relative to the observation time, not the earlier selection time.
    Each look-ahead is set from its own consumer, with no general rule between them.
- **Catch-up is a guarantee coefficient, but its effect is mixed.** A smaller catch-up makes more validators ready
  (shorter `cDur`), which weakens the sleepy and outage participation premises, but it also starts the healthy
  progress window (`healthyLive`, `healedSafe`, `prog [ready, …]`) earlier, so a catch-up change can make those
  rows incomparable with the former ones. The outage participation catch-up is the maximum of `cDur` and
  `η·ΔAC − 1`, so reducing `cDur` below the latter does not change outage participation.
- **Deep FG sources share one outer gap (scope S1).** With deep sources on
  (`Setup.deepDepth = some D`), the heal-time argument needs `11 + healMargin(X) ≤ 4D`: no deep source at a height
  above `H_z` is old enough before the heal. The contract admits only those gaps (`DeepAdmits`, the index
  `{X : ℕ+ // DeepAdmits S A X}`), and one shared `X` indexes every row, because `Contract` has a single `Idx` that
  every row family quantifies over, and `ProgressReq` has no conjunction to carry a per-family bound. Splitting the
  rows needs a second headline conjunct in the instance statements (S2) or a per-family index filter in the core
  `Contract` (S3). The cost: under `some D` the sleepy, healthy and healed-safety rows, and the continuation
  rows of `GoldilocksContinues` (stated at the same headline contract), all lose the gaps
  `X > xMax(D) = ⌊(4D − 235)/36⌋` at `k = 2`, `δ_t = 6`, `G = 0` (`D = 300` keeps `X ≤ 26`), although the paper
  sketch gives Sleepy safety and liveness under the live-lock anchor with no gap bound. S2 or S3 is the upgrade path;
  proving the healthy rows for every `X` (S4) would remove the restriction. At `deepDepth = none` every gap is
  admitted (`deep_final` is vacuous), up to the reindexing `{X // DeepAdmits S A X} ≃ ℕ+`. The depth must admit the
  final pattern's tolerance gap `3·finalSlots + 2` (`deep_final`; `ProgressTolerant` needs `span + 2 ≤ gap` for every
  provided capability), so `4D ≥ 24k + 20δ_t + 108·finalSlots + 139 + 5G`: at stock numbers `D ≥ 131`, where
  `X ≤ 8` (`xMax(131) = 8`, exactly the final pattern's gap). S2 keeps this bound, since `ProgressTolerant` is
  checked at the restricted headline contract; S3 would keep the stock least depth at `D ≥ 68` (gap `1` admitted),
  since its tolerance witness comes from the unrestricted index while the healthy rows read only admitted gaps.
  At stock numbers (`k = 2`, `δ_t = 6`, `finalSlots = 2`, `G = 0`) the bound is `523 ≤ 4D`, and the least such
  depth is `D = 131` (`4D = 524`). Every claim at the headline contract, `GoldilocksContinues` included, holds
  only for assumption sets `A` that satisfy `deep_final` (a field of `ContractAssumptions`) and at admitted gaps.
- **Deep FG sources: a reset budget in the generic healing contract.** A deep
  candidate of state height above `H_z` is excluded only until the end `c_z + 4DΔ` of the deep quarantine, after
  which a high source need not be a fast lock. `ACHealing` carries an abstract `ResetAdmissible : Time → Time → Prop`
  (default `fun _ _ => True`); `heal_after_reset`, `HealthyReadPoint.healed`, `HealthyReadPoint.proposal` and
  `ResetHealBudgetSupply` take or provide this predicate at the same start `a` of `ResetWithin` (at most `warmup`
  slots before the reset, and after `c_z`). `GoldilocksHealingData` pins the
  Goldilocks supplier by `O.ResetAdmissible = ResetInBudget sp.toParams sp.deepDepth O.drain`. `ResetInBudget`
  stays in Generic: the slot after the drain, counted from that start, is at most the given depth in slots after `c_z`;
  with `sp.deepDepth = none` the bound is vacuous.
  Origin and compatibility arguments stay in the concrete Goldilocks proof, not in the generic reset contract.

## Regimes

- **The generic outage has run-wide η-sleepy participation and no always-awake participation premise.**
  `System.Outage` has exactly four clauses: `OutageTimes`, `OutageNet`, population η-sleepy participation, and
  η-sleepy participation inside every nonempty committee selected in the look-back. Both participation clauses hold
  at every `t ∈ [0, horizon]` with catch-up `max cDur (η·ΔAC − 1)`. Selection times are clamped to `0`: the
  shifted selection reads `max 0 (t − δ)`, never a pre-run time. Validators may sleep and wake; those awake
  somewhere in the look-back but not ready count against its participation bound. This supplies a continuously
  awake support set without requiring every honest participant to stay awake. `CorrectProtocol.persists` still
  protects every reader ready with `cDur` from `b₁ + recovery·Δ` (`ProtectedReadyFrom`).
- **The Goldilocks outage regime uses `η = 8k + 6` and `θ = ½`.** The look-back covers the proof window and
  the participation catch-up makes its ready validators awake throughout that window (§"Contract numbers").
  Both look-aheads are `5`, so the population and committee inequalities use one retained view. At `η = 0`,
  the generic participation clauses reduce to plain sleepy with `cDur`; `Params.standard` keeps that default.
- **Outage participation is η-sleepy, without an always-awake set.** Honest validators may fall asleep inside
  the proof window; instead, the θ-fraction participation bound over the look-back holds at every run time, in
  the population and in every nonempty committee selected in the look-back (a majority at the Goldilocks
  `θ = ½`). Increasing `η` strengthens this participation premise.
- **Sleepy and Outage owe nothing for slow messages** (§"Network and delivery"); only Healthy does.
- **Committee clause of the outage regime.** `System.Outage` also reads the external selection
  (`External.selected`: in the model, the actual selection of the protocol's public `participationRole` at the
  observation slot, the whole population when it has none). Its look-back committee clause asks η-sleepy
  participation, at every run time `t`, inside each nonempty committee selected at `max 0 (t − δ)` for
  `δ ∈ [0, η·ΔAC]`, with the outage catch-up and its own look-ahead `committeeAhead·ΔAC`. Reasons: a committee
  protocol counts its votes inside the slot's committee, so its outage argument needs the participation bound there,
  not only in the population; quantifying over the look-back reaches every committee the proof counts at one
  common observation time, with one ready set and fault charge, and no run-dependent band; a committee is the one
  selected for its observation slot, and a later fault charge reads that same set rather than selecting again.
  The clause is vacuous at empty selections; at a population-wide selection with `committeeAhead ≤ ahead` it
  follows from the population clause, so a protocol without a participation role meets exactly the population
  regime at such numbers.
- **Committee clauses of the sleepy and healthy regimes.** Sleepy retains its population participation condition
  and adds the same condition inside selected committees, without look-back and with the committee look-ahead.
  Healthy retains the population fault fraction β and uses the contract fraction βK for each nonempty committee
  selected from GST onward, charging faults at the horizon. Correctness statements are parameterized; instances
  supply their concrete fractions. Full-selection healthy equivalence takes β ≤ βK explicitly:
  it makes the population bound imply the committee bound at full selection, but is not an admissibility
  restriction. The standard and Goldilocks values β = ⅓ and βK = ½ satisfy it. The proofs of the
  healthy claims take the facts about the quorum rule (`HealthyFacts`) and `CommitteeHalfFit` (βK ≤ ½); a fixed
  validator set derives the facts from β ≤ ⅓. Population thresholds serve population claims; committee bounds serve committee-counted claims.
- **Faults of a changing set are charged while the set is in use** (`FaultsBelow` in `Spec/Dynamic/Correct`). A set, for
  Goldilocks a table of requests, is charged with the validators faulty at the moment an honest node is the first to take
  a step that it decides, here to accept a block that the table tests, and at no other moment. A charge at the end of the run would count every validator that ever exited, because every honest node once
  had the genesis table at its head.
- **Weak subjectivity is a premise next to the changing-set statement** (`Milestones/TableRule/Checkpoint`), for one public period
  `W`; the execution model and the static statement do not mention it. It says that the finalized block of a node that
  is the first to accept a block is not strictly behind what an honest node had finalized `W` earlier. With less than
  `β` of faults in the active set, and in what left it less than `W` ago, it implies the bound above
  (`faultsBelow_of_active`). The run that it excludes: all genesis validators are replaced and exit, their exits are
  applied by all tables of a finalized block, and they turn faulty more than `W` later. A node that still has genesis
  finalized, because it was offline or cut off, is shown a fork that they sign from genesis on. It accepts the fork and
  finalizes it. A fixed set has no such run: a fork needs a third of the same validators to be faulty, which its bound
  excludes until the end of the run.
- **The model has no operation that starts a node from a checkpoint**, to keep the generic core small. A syncing node
  that first receives the chain up to a block whose state finalizes its checkpoint is covered. (The chain up to the
  checkpoint alone is not enough: a block never finalizes itself.) Runs in which it gets another new block before that
  are excluded, not proved safe, even if that block is harmless.
- **A table is charged at every first acceptance, not only at blocks that seem to matter.** Charging only blocks with a
  passing test or an honest proposer was considered, so that a harmless block given to a syncing node would not end the
  claims. It does not close the gap. A faulty proposer can publish an old block of its own again under a new root, with
  the same honest votes. The copy passes the same test (`twin_passes`, `ConsensusLeanTest/Valset/Mechanisms`), repeats
  what everyone finalized, and still charges the old tables. Charging a test only if faulty votes decide it fails too:
  exited validators can add their votes to the same harmless target. Either charge would only weaken an assumption, so
  it can be added later, at the price of one more trusted definition.
- **Exited validators and the available chain.** They must stay awake while honest, and they count in any committee
  that selects them, with the faults at the end of the run, because the available chain keeps its own committee.
- **Node-level regime rows.** The node-level rows R.1, R.2, R.7 and R.8 (`Milestones/Statements/Regimes/{Sleepy,
  Always}`) are proved milestones, and the obligations proof uses their definitions. The node-level rows R.3–R.6
  (healed, final, outage, weak continuation) are not stated: R.3–R.5 correspond to the generic rows `healedSafe`,
  `healthyLive` (through `ShapeObligations.correct`) and `persists` of `MeetsObligations`, and R.6 (weak
  continuation) has no generic row. None of them was proved or reached by Challenge, Solution or the endpoint.
- **No cross-node nesting statement.** Cross-node compatibility follows from healed safety plus R.8's
  `OutputsNested`: a finalized read is below its node's confirmed read, which is compatible with the other ready
  confirmed read. The same-instant ancestry is false (a carrier-delay replay shows it), and a lagged ancestry is not
  stated. This does not change R.8's local nesting.

## Goldilocks model choices

### The node as a chain shape

- **The Goldilocks node as a generic shape, simulated rather than equated** (`AsChainShape`). The wire format and
  digest are the refinement's choices, not the spec's:
  - `n`-independent bodies (the family needs one body type for every parameter set; a fixed-`n` body was rejected);
  - canonical signed objects (a block's header carries the canonical objects of its payload, so the engine's view
    contains the evidence G1.5 needs);
  - a digest from the engine's hash with the genesis root as a parameter. A header names genesis only by the
    constructor `.root`; no digest maps to the genesis root (`taggedRoot`), so `RootOk` holds by construction.
- **Step order** `[poll, poll, pollPropose, propose, poll, poll]`. The node's tick is the poll proposal step at the
  public times (a duty, so it runs only awake; putting it in `clock` was rejected since `clock` runs asleep). Two
  leading polls release the bodies queued since the last tick, so that a proposal carries only released objects
  (filtering own objects out of the proposal was rejected; a held own attestation needs no filter either, since it
  is not in the pool, see the late-release entry below); the trailing polls run the FG update and drain the tick's
  vote and attestation.
- **State.** The family's state is a Goldilocks state at every proof of `1 ≤ n` (`PubState`; a `dite`/cast family
  was rejected).
- **Simulation.** `SimulatesAt` maps engine cuts to node cuts with a monotone `ι` and relates ticks, deliveries
  (`DeliverSeq`, one group per canonical object), restarts and releases; releases and relays are related at the
  delivery time (`ReleasedFrom`, `RelayedFrom`). The proposer is the run's selection (`runProposer`), and
  `selValid_proposer` (`ConsensusLeanTest/Goldilocks/Refinement/Simulation.lean`) derives the proposer equation
  from `SelValid`, so engine-level Goldilocks theorems carry no proposer-selection hypothesis.
- **The spec block carries the engine's input.** The engine hashes the whole header `(parent, pos, input, info)`
  and `compile` writes `input := encodeTxs mempool` outside the shape's `Info`, so two engine blocks differing only
  in `input` have different hashes; without the field they would have one spec content, `RootOk` with one digest
  could not hold of both, and the refinement could not be stated faithfully. So `Common.Block` has a field
  `input : Nat`, the digest is over `(parent, slot, input, FG payload, AC payload)`, and the node's tick event
  carries the input (`Node.Event.tick x`; `mkBlock` writes it; the AC never reads it). Rejected: the input through
  the AC payload via `ACInterface.proposal`, which changes the generic AC interface, the AC payload pair and every
  proved AC file; the field leaves the AC and FG-store lemmas (generic in the block type) intact. The spec has
  the same field (`specs/goldilocks/tex/shared/composition.tex` §"Blocks").
- **The proposer schedule is not runtime data.** The runtime `Params` and `FGParams` have no proposer schedule:
  since a node accepts only what selected keys signed (`Run.accepts`), `Store`, `NodeState` and `ACInterface` need not
  know the selected identity. The schedule is passed separately to node tick/proposal semantics and to the
  statements that refer to the slot proposer; the simulation supplies it from the run's selection. Genesis uses a
  fixed validator index, not the slot-zero proposer. Reason: no repeated state transports and no arbitrary schedule
  hidden in runtime data. The engine's `dutyStep` gates both state mutation and release on selection.
  Delivered-block proposer correspondence is an explicit `LocalRun.proposerCredential` obligation, including
  faulty signers, proved for the canonical simulation by `simTrace_proposerCredential` (`Lemmas/Simulation/RunSchedule`).
- **Restart is an order-free bulk stamp.** A restart keeps locks, `latestConfirmed` and `mayVote`,
  resets the remaining fields, sets `restartTime` to its time, and stamps genesis `⊥`, other
  roots in the frame `ETime.of t`, and outside roots `⊤`. It emits nothing and admits no votes.
  No replay order is a protocol parameter: stamping observes no enumeration, including on raw inputs.
  Forgetting an order from a setup has a section for every validator count, including zero:
  classically choose a parent-order enumeration when one exists, and otherwise use the empty list.
  This construction uses only the validator count and genesis root, not runtime parameters or a
  positive-validator hypothesis. The projection and section are not an isomorphism of setup types.
  Restart preserves stored lock expiries; it does not recalculate them from the restart time.
- **The publisher.** Successful block cuts, including own-proposal acceptance, enqueue signed timestamped wrappers;
  duplicate or refused calls do not. A durable node-root-to-wrapper map supplies the exact same-origin parent; the
  next selected poll drains the event queue in acceptance order through `releaseAll`, after the vote/attestation
  polling. A missing non-genesis parent produces no candidate, and a reachable-state invariant must exclude that
  case. Candidate construction is not successful publication: the publication contracts need their own
  prefix-guard and provenance proofs, and release analyses must account for the forwarding releases and their
  additions to `seen`.
- **Late release of signed FG attestations.** A validator may sign an FG attestation and publish it later, on a
  per-validator release schedule (`Setup.release`), with a release gap `R` in the contract next to the signing gap
  `G`. Choices:
  - *The own attestation is admitted at release.* `fg_attest` and the record `Λ` change at the
    signing tick. The node's own `on_attestation`, which admits the attestation to its pool, runs at the signing
    when the schedule allows release then, and otherwise when it publishes its held attestations, before that
    time's later FG update. So a held attestation is in the record but not in the pool, and the proposal carries
    every eligible attestation of the pool (`proposal_attestations`) with no filter; the tick event is
    `Node.Event.tick x fgDue`. Rejected: admitting the own attestation at the signing and filtering held
    attestations out of the own proposal (the filter needs a list of held attestations on the tick event, an omission law in
    the run model and a kept-rows premise in the healing statements); a contract premise that every slot start
    allows release (it restricts every schedule); publishing held attestations inside the block (it would deliver
    them within `ΔAC` and undo the hold).
  - *The pool is in admission order.* An own attestation enters the pool at its release, after attestations of
    other validators admitted meanwhile, so the pool order can differ from signing order and from publication
    order. Nothing reads the pool order beyond `proposal_attestations` keeping it.
  - *`R = 0` is a relation, not an equality.* With the schedule that always releases, nothing is ever held, and a tick
    admits to the pool exactly the attestation that its FG update signs. In the canonical trace that admission is its own
    `.attestation` group right after the tick group. So the run at `R = 0` relates to a run without a release schedule by
    this placement of the own admission; it is not the same run. Lean does not state this relation.
  - *Own publications are exempt from the cross-validator phase order.* The three phase-order clauses
    (`Node.LocalRun.phase_order`, `Growing.LocalRun.phase_order`, `RunOrder.phase`) order two groups of one time
    by phase unless the earlier one is another node's own publication (`RunTrace.OwnPublicationAt`). So the trace
    emits a node's own admissions right after its own tick, where the engine has them, and the engine state agrees
    with the trace state at every cut. `OwnPublicationAt` is structural: an `.attestation` group with the node's
    own signer field that adds a new pool entry, in a contiguous tail of such groups of that node right after its
    tick. On an arbitrary run trace it does not certify that the attestation came from the node's own release
    rather than a wire receipt, and no such converse is claimed. The canonical trace's phase-order proof
    (`Lemmas/Simulation/NodeRunSchedule`) is narrower: it locates each group in its engine event and uses the
    engine's event order to isolate the actual tick-admission tail, which it then shows is an own publication; a
    wire delivery cannot produce the exempted inversion there, and order within one node is kept unconditionally.
    Rejected: emitting the admissions after the time's last tick, which needed either a premise on
    `RunMap.state_eq` ("the cut is not inside a tick phase after the node's own tick"), an artifact of the trace
    layout, or a representative-cut index on `RunMap` (`repIdx`; it loses the joint-state equality of the nodes at
    one engine cut).
  - *A separate queue.* Held attestations wait in `held`, never in the vote outbox, so a held attestation never
    delays an AC vote. AC votes are never held: the sleepy and confirmation arguments count honest votes by their
    deadlines.
  - *Release all at once.* The first selected poll after the tick step of a time at which the node is awake and the
    schedule allows release publishes every held attestation, oldest first, at the end of its batch. Moving them
    into the outbox (one body per poll) was rejected: a backlog could push a release past the gap bound.
  - *Contract form.* `R` is charged like `G`: the final anchor spacing becomes `⌈(6 + F + R + G)/4⌉` and the FG
    delay bound `F` is unchanged. Rejected: folding `R` into the FG delay bound (it narrows the networks the
    contract covers and is never tighter), and merging `R` into `G` (it would charge the heal margin for waits
    that delay no report).
  - *Proofs.* A held attestation is extra FG delay `RΔ`. L0 delivers only from a sender honest at release, so the
    run-level delivery premise under growing faults asks the signer to be honest when its release falls due, for
    its own signing and the self-admission that follows it, and for no other admission. The release gap enters
    the proofs only through `Obligations.releaseGapAt_of_assumptions` (`release_liveness`), so the supplier run data
    (`GoldilocksRunData`) carries no release conjunct.
- **Collision transport targets the constructed trace.** It targets the canonical trace constructed from the
  engine run, not every simulation witness: simulation coverage alone does not identify all block calls with
  engine objects. Tagged genesis roots make freshness unconditional, so neither transport nor finalized
  accountability assumes it.

### Protocol rules

- **Declared votes merge only from the only proposal of the tree** (`AC.OnlyProposal`). With two or more slot-`s`
  blocks in the frame's tree, a voter merges no declarations. A block outside the current tree neither supplies
  declarations nor prevents merging from a block in it. A refused block counts if a later delivery brings it into
  the tree. If finality removes one of two accepted proposals before the vote, the remaining proposal is again
  eligible for merging. This test concerns the current frame; it does not undo earlier effects of block acceptance.
  Rejected: counting every signed proposal received, as ePBS does. No stated guarantee requires that stronger
  test, and it would require the AC to remember refused proposals. A signed proposal that never enters the tree
  could then prevent merging from the only proposal in it.
- **Proposal construction is read-only.** `acProposal` unlocks a working copy for the parent
  walk and anchor, then returns the original state. The proposer processes its block through the
  ordinary `onBlock` handler from that unchanged prestate; that handler's vote uses its own
  frame and merged view. The generic interface requires the parent to extend `F`, not to
  equal the served head of the returned state. Requirement ids 1–3 and 5 are kept; there is no
  requirement 4. The virtually unlocked head equality is Goldilocks-specific.
- **The FG quorum is a rule of the chain.** `Params.quorum` (`FG.QuorumRule`) says which signers are a quorum for the
  tests of a block, as a function of the chain that the block extends (`ChainState.chain`). Its laws: adding signers
  keeps a quorum, and two quorums for the same chain share a signer. The rule reads the parent's chain, so the test
  belongs to the state that is extended and a block cannot change its own quorum. The certified protocols use
  `QuorumRule.stock`, `⌈2n/3⌉` signers on every chain: `Setup.quorum` and `EpbsParams.quorum` are fields. The certified statements
  assume that they are the stock rule; the statements with dynasties set the dynasty rule. FG lemmas that do not count signers hold for every rule; the others assume
  `FGParams.StockRule`. The rule is a parameter so that validator sets that change need no second copy of the FG.
- **Graded fast locks.** Each lock carries its own expiry, fixed at the write; a lock is live at `t` while
  `slot(t) ≤ l.expiry` (`Lock.LiveAt`); unlock and the move back keep it, and a restart keeps the locks. A slow lock
  of slot `s` gets `s + k`. A fast lock of slot `s` gets `fastExpiry`, `min(s + k, E + c)`, with `E` the
  latest expiry of the node's live fast locks of earlier slots; it gets `min(s + k, s + c)` when no live fast lock of an
  earlier slot remains (a gap in fast confirmations shortens it only once those locks have expired). There is no inner
  `max(s + 2, …)`: on a lawful run every lock of `E` is live and `c ≥ 2`, so `E + c ≥ s + 2` already, given the `LocksWF`
  cap and a legal write slot (`s ≤ slot t`); raw inputs with uncapped expiries or `s > slot t` can give less.
  `c ≥ 2` is a parameter (`ACParams.c`, `Setup.c`, no `c ≤ k`) that no coefficient reads. The cap is at the write; "a live lock
  is recent" comes from the run invariant `l.slot + 2 ≤ l.expiry ≤ l.slot + k` (`LocksWF`). The rule's four
  choices:
  - **per-slot `E`**: `E` counts only fast locks of earlier slots (`l.slot < s`). Without it, repeated optimistic
    writes within one slot ratchet the expiry up to the cap; with it, the deadline grows by `c` per slot.
  - **`E` is not filtered by branch**: it is the node's local fast-lock history, not support for the branch, so a
    fast lock unlocked or moved back to `Φ.F` still feeds `E`, as do optimistic locks on genesis or on a common
    prefix. Such a lock vetoes nothing, and no proof reads `E` beyond the bounds `[s + 2, s + k]`, so a filter would
    add text and buy nothing.
  - **independent fast and slow writes**: over the path, the deepest fast block gets a fast lock with
    `fastExpiry` and the deepest slow block a slow lock with `s + k`, each written when it exists. The earlier form
    (a slow-qualified update's fast lock getting `s + k`, "keep the highest deadline") was dropped: the spec loses
    `lockBlock`, its conditional and the `≠ D` clause, and `SlowLockAt` loses two clauses. The outage arming uses
    the slow lock, and no statement needs the deeper fast block to live more than two slots.
  - **the veto stops only the record**: a result that conflicts with a live lock leaves `latest_confirmed`
    unchanged, but the locks are still written, over the blocks of the result's path that conflict with no live
    lock. This closes the veto branch of the outage cover base, and an unvetoed update behaves exactly as before
    (the filter is vacuous). The fast write is kept as well (over a slow-only alternative). Its pre-GST effects
    are bounded, pre-GST only, and leave `MeetsObligations` untouched: (i) the fast write is an FG source, so a
    vetoed node may lose a finality bit; this is not veto-specific, since an unvetoed node with the same pool, no
    lock and no FG view of the later block fast-locks the same ancestor and loses the same bit, while a node that
    already holds that block normalizes the lock to a compatible viable ancestor and does not; (ii) a vetoed slow
    lock may pin the node up to `k − 1` slots beyond the vetoing lock's expiry.

  `fastSelect` stays the raw test, so A1.4 (b) (`OptimisticNextUpdate`) keeps its meaning. `LocksMoveBack` states
  the shape of the new locks, and `MovesBack` also keeps the expiry (a strengthening). Through
  `FastUpdateAt`/`FastLockAt` the scope of A1.2, A1.5, A1.9 and C1.1 covers the fast locks
  of vetoed updates (their arguments read the counted votes and `Carry`, not the record). No coefficient depends on
  the rule. The LaTeX is `specs/goldilocks/tex/goldilocks-spec.tex` §"Locks" and §"Confirmation" (claims OC1).
  Witnesses at `k = 6`, `c = 2`: `ConsensusLeanTest/Goldilocks/AC/GradedLocks.lean`.
- **Full-tree fallback for an honest vote's head.** `tryVote` walks the viable tree of `AC.voteDomain`: the voter
  block tree when its viable tree in the current frame is nonempty, else the whole frame tree. `voterBlockTree`
  keeps its meaning, so `ViableAtVote` and every trusted statement are unchanged in meaning: the smallest trusted
  diff.
- **`ac_to_fg` returns only `fg_confirmed`** (or `⊥`). Nothing read the returned head: the node discards it, and
  under loose BJ the finality pair comes from `finality_pair(Λ, σ_e)` on the source's entry state. So
  `ACInterface.toFG`, `AC.acToFG` and `Node.acToFG` have no head component; requirement 1 (`ReqHeads`) has no
  returned-head clause, requirement 2 (`ReqSource`) has no "the returned head extends it", and `Compose.SourceHeld`
  has no such conjunct. No consumer of either fact existed, so they were dropped rather than restated on `ac_head`.
  The node and the family behave as before (only an unread return value went), and the LaTeX (SPEC requirements 1
  and 2, claims A0.6) agrees.
- **Unlocking is frame-dependent.** A proposer's lock surviving its own `unlock` does not imply that it
  survives a voter's `unlock`: `opponents` counts only support votes whose heads are in the frame's tree.
  A voter whose `Σ.F` is below the proposer's can count more opponents against the same votes.
  `unlockTarget_frame_dependent` (`ConsensusLeanTest/Goldilocks/AC/UnlockFrame`) demonstrates this at the
  lock-code level, not in a reachable run satisfying the premises of claims HS.3. Lean does not state HS.3.

- **Only the highest live lock counts.** The veto (`conflictsWithLock`) and the anchor (`getAnchor`), which also bounds
  the deep sources, read one block, `highestLiveLock`: the highest block of the live locks, fast or slow
  (`deepest` of `liveLockBlocks`, equal depths broken by the smaller root), or `none` when no lock is live. A result
  is vetoed when a highest live lock exists and the result conflicts with it; the anchor is the higher of it and
  `F`; the update's path filter and the optimistic clause go through `conflictsWithLock`, so they become
  single-block tests with no change of text in `Confirmation`. Reason: one rule is read in several places, and the
  invariant already makes the live lock blocks of a lawful run a chain (`live_locks_chain`), so the highest block
  is the whole of the lock effect there. The old forms agree with the new ones on a frame where the projected live
  lock blocks form a chain, and `getAnchor` agrees on every `FrameOK` frame. They can differ on a lock set whose
  live blocks are siblings: for siblings `H` and `K` with `H` the higher, the old veto rejects the candidate `H`
  (it conflicts with `K`), the new one accepts it. Such a set does not arise on a lawful run from a start that
  preserves the invariant. Where it can arise, the meaning of a raw definition changes: the raw predicates
  `FastUpdateAt`, `SlowLockAt` and `OptimisticLockAt` (the last through `optimisticSelect`, whose candidate test
  contains the veto), and the trace shapes that do not constrain the stored locks: `ACLocalRun` from
  an arbitrary `ini` (no `VoteStart`). `UpdateAt` and `ResultAt` read no veto or
  anchor and are unchanged. The test
  `highest_lock_sibling_tip` states the new behaviour on such a set, and the singleton-lock rejections are
  unchanged. The pq-dc specification follows after this lands.
### Committee modelling

- **One family for every vote binding.** `goldilocks S` is the Goldilocks family at a
  `Setup` with a mandatory `VoteBinding`: the signing kinds, their public selection at each population, the participation
  kind, and a proof that every selection is nonempty at a nonempty population. The population binding `stock` has
  no kind; `committee sel hsel` has the one historical vote kind `VoteKind.vote`, selected by `sel`. Codec, state
  machine and step order are the same for every binding.
- **The population binding is the specification.** The specification's committee of every slot is all of `V`, and
  `goldilocks {S with vote := stock}` selects it explicitly. At `stock` every committee definition reduces to the
  specification's: votes are signed in the poll role, `mayVote` holds at every slot, `committeeSize = n`, and the
  committee clause of `System.Outage` at the Goldilocks contract (committee look-ahead `5 ≤ 5`, the population
  one) reads full committees, where `EtaSleepyOn.committee_univ` derives it from the population clause.
  The test `ConsensusLeanTest/Goldilocks/VoteBinding.lean` exercises a proper-subset binding of one key per
  slot. Which certified statement holds at which binding is in §"Trusted surface and Challenge scope".
  Stock-only consumers specialize binding-generic queries explicitly at `goldilocks {S with vote := stock}`. The growing queries `FinalQueryAt`, `HealthyPreparationQueryAt` and `ConfirmedQueryAt`, and the final-window extraction, take every `S : Setup`; this does not by itself generalize every supplier or the endpoint. Their stock users pass `{S with vote := stock}`.
  The certified statements and `meetsObligations_growing` hold at every vote binding
  (`goldilocks S`, for every `S : Setup` with the stock quorum rule). Source contract assumptions
  and coefficients retain their original setup index; stock query consumers reconstruct the same assumption
  fields locally when the query requires the updated setup index.
- **Votes leave through the poll outbox and are signed in their historical role.** No binding
  schedules a committee duty (`kinds := []`): the AC emits a vote at a delivery or a tick, the shape queues it, and
  a selected poll can release it, possibly in a later slot. A duty returns each candidate with the
  role to sign it in (`Protocol.act`); the engine signs a candidate only if the node's key is selected for
  both the duty's role and the candidate's role (`Run.signedCandidate`). Goldilocks's `pollRole`
  gives a decodable head vote of slot `s` the role `voteRole s` (`.duty s .vote` for a committee, `.poll` for `stock`)
  and every other polled body `.poll`. Reasons: this is the per-candidate historical role, so
  a vote's signature binds its slot's committee whatever its release time, and a node accepts a vote only if
  its signer, faulty or not, is selected for the role it signs in (`Run.accepts`); poll scheduling
  and release order stay those of the population binding. Restricting these roles to duty roles was rejected:
  the population vote role is `.poll`, which is not of the form `.duty s k`, and the check on arrival already ties the vote's
  role to its signer's selection.
- **The `mayVote` gate.** `ACState.mayVote s` is the node's own permission to vote in slot `s`. For a committee
  binding, `installVote` sets it at `init` from the actual own-role membership the engine passes
  (`mayVote s = p (voteRole s)`), and it is kept across restarts (§"Correctness and the review statements");
  `stock` leaves it `true`. `tryVote` runs its guards and records `votedSlot`
  whether or not the permission holds, and admits, emits and optimistically checks its own vote only when it
  holds. Reasons: a non-member never signs a vote, so the honest pools and views hold only committee votes (P and
  T below); the AC reads its permission as state, never a selection; a denied slot is spent as a cast one is.
- **Thresholds count the committee.** `ACParams.committeeSize` (`VoteBinding.committeeSize`: `n` at `stock`,
  `min m n` for `.sized m`, `|keys|` for `.fixed keys`) is the denominator of the fast test
  (`committeeSize ≤ 2·score`), the optimistic test (`3·committeeSize ≤ 4·|voters|`) and the unlock bound
  (`2·|opponents| < committeeSize`). The AC step statements read a slot dictionary `CommitteeDict` of
  `committeeSize` members per slot with three facts: P (`CommitteeP`, honest pools and optimistic-check states hold
  only committee signatures), T (`CommitteeT`, the merged views of honest votes count only committee members; membership, not signatures: a counted declared head vote need not have been signed) and CS (`FaultBoundK`, fewer
  faulty than honest, awake and joined members). `CommitteeDict.BindsSel` is the one link from a dictionary to the
  run's actual selection of `voteRole s`.
- **Statements at population-sized committees take the size equation as a premise.** The run records
  `GoldilocksRun`, `Growing.GoldilocksRun`, `AC.ACRun` and `AC.Growing.ACRun` state the
  run and trace laws only, for every vote binding, and carry no committee size. A milestone statement proved or
  stated for population-sized committees takes `sp.committeeSize = sp.n` as a premise. The growing-fault R.2 rows
  `Regimes.Growing.IncludeSleepy` and `GrowSleepy` (`Results/Statements/SleepyGrowth`) are stated at a slot
  dictionary `K` instead: from its committee start, with its committee facts and its committee support
  `CommitteeSleepy`, and no size equation. The shared healing premises for a fixed honest set, `Healing.HSShared`, also take a slot dictionary `K` and carry its committee facts
  (`Compose.Growing.CommitteeFacts` at the constant honest set: committee sizes, P and the gate; it has no
  `hFrame` premise on the blocks of frames, since a valid block may declare a non-member, and T follows from P)
  and CS2 for every slot after the slot of
  `ḡ` (`twoK`; no count at a slot that starts at or before `ḡ`). CS (`FaultBoundK`) is not a premise: the proofs
  derive it where they count, at slots whose previous slot starts after `ḡ`. `GoldilocksRunData`, the run conjunct of
  `GoldilocksHealingData`, does not carry the size equation as a field: its `Run` equation is the
  committee-start run with `0 < committeeSize`, every slot committee of size `committeeSize`, and
  `NoCollRun → CommitteeFacts`, and its `start` equation is the committee start.
  The lemmas on those chains take it as an explicit
  argument `hstock`; at the population binding it holds by `rfl`. No certified statement reaches any of them;
  each is the population-binding case of a statement whose committee form is not stated. Reason: the run records
  hold at every binding, so the premise marks exactly the statements that need population-sized committees.
- **No bridge from a growing-fault milestone statement to its static counterpart is kept** (the `*_of_growing`
  theorems at `H := fun _ => H₀`, for AC, Compose, FGStore, Healing and Regimes, with the `*_const` vocabulary
  lemmas only they used), since none has a caller: a retained result is stated and proved in its growing or committee
  form, and agreement with the static form is not a check. The one constant-set lemma kept is
  `Growing.LocalRun.const_iff` (`ConsensusLean/ProtocolBlocks/Lemmas/Growing/Compose/Const`), which downstream code uses.

### Layout of the instance proofs

- **Simulation and obligations are separate closures.** The proofs split by import closure into
  `Lemmas/Simulation` (the simulation interface and its proofs, namespace `Goldilocks.Simulation`), which
  never imports the obligations, and `Lemmas/Obligations` (namespace
  `Goldilocks.Obligations`). The field theorems of the obligations proof
  (`Lemmas/Growing/Obligations/Concrete`) follow `MeetsObligations`: `meetsObligations_*_growing`, with the
  endpoint `Growing.meetsObligations_growing`; there is no separate constant-fault assembly.
  Block-acceptance names (`accepted_tree`, `accepted_in_view_at`, `accepted_child_decodes_at`, …) are a different concept.
- **`Generic` names the interface family.** The namespace `Consensus.Goldilocks.Generic` holds the interface
  contracts `ACRun`, `ACHealing` and `ACCorrectLocal` (`Milestones/Statements/Generic`) and their suppliers. The
  name does not claim that every declaration in the namespace is protocol-independent. Concrete Goldilocks members
  include the adapters in `Lemmas/Growing/Simulation` (`GoldilocksBridge`, `GoldilocksClaimSuppliers`,
  `GoldilocksHealing`, `GoldilocksLocal`, `GoldilocksReadPoint`, `SleepyWindows`),
  `Lemmas/Growing/Healing/Supply/Fields`, `Lemmas/Growing/Healing/CommitteeFaults`,
  `Lemmas/Growing/Outage/ReadPoint`, the `Generic.SleepyLayer1` statements with their proofs in
  `Lemmas/Growing/Sleepy/Node/{Layer1,Layer1Proofs}`, and the contract
  `Milestones/Statements/Compose/GoldilocksBridge`. Placement and the checked imports (`scripts/boundaries.toml`)
  enforce the statement/proof separation, not the namespace.
- **The Baseline sheet and its tests were removed.** The earlier pinned properties sheet was never approved and
  was off every live path: nothing in the closure of `Challenge`, `Solution` or the obligations endpoint imported
  it. The positive controls keep their own copy of its schema and skeleton (`Tests.Controls.ctrlSchema`,
  `ctrlSkeleton`).
- **Outage recovery uses rows signed while honest.** For any quorum rule, `FaultyFail` excludes a
  quorum of faulty signers when an honest node first accepts a block. `historical_facts` supplies
  the rows naming cached blocks. For a crossing, `entry_at_height` identifies the entry on the
  held branch and `left_rows` supplies a signed row naming that entry. Both use honesty at signing,
  even if the signer is faulty at the read. The same lock induction and restored-vote argument
  (`outage_lock_protected_from_service_with`) then protect the confirmed read. The stock rule
  derives `FaultyFail` from the outage population bound.

## ePBS model choices

The ePBS family keeps its own rules where the payload split forces them or where a choice was made for this model.
Each entry states the current rule and its recorded reason; a rule that differs from stock Goldilocks without a
recorded reason says so. The rules are in `specs/epbs-goldilocks/tex/spec.tex`.

- **Transactions travel only in payloads.** A beacon block carries none, as in Ethereum. The ledger reads the payload
  of a FULL block whose binding envelope the reader holds (`Family.out`). So liveness needs builders, and the
  statements assume that good slots recur (`GoodSlotsOn`): every window of `N` slots has one with an honest, ready
  proposer, a builder whose payload has every available transaction that the chain lacks, a payload that is out one
  delay into the slot, and a payload committee with an honest, ready majority of the seats that can vote. The four
  have to meet in one slot: if they recur in different slots, no payload may ever get in. Safety assumes none of them,
  and the statements say so in separate clauses. The shared definition (`Spec/Correct`) does not change: ePBS adds the
  premise to its own regimes and advertises its own latencies (`epbsTxAdvert`). There is no rule for proposers
  that would defend good slots: a proposer takes the first outside bid that it holds, so one faulty validator that bids
  early and withholds its payloads can win every slot. The premise carries this, and `docs/definition.md` says so.
- **Requests to join or leave travel in payloads too.** The input of a beacon block is the payload that it builds on
  (`Item.beacon`), as Gloas processes the parent's execution payload in the next block. So a request counts for the
  validator set from the first block that builds on its payload, and nobody is promised to join or leave while good
  slots do not recur. A finalized request takes effect whatever the builders do (`EpbsRequestsRun`). Requests are not
  authenticated in this model: whoever builds a payload can write a deposit or an exit for anybody. The bound on the
  faulty weight is about the sets that the chain uses, so safety covers that case only as far as the bound holds.
- **Locks are projected at every read, onto the refined domain.** A lock stores the node it was written for until
  the node next rewrites its locks: at its HEAD vote (`tryHead` stores `walk`'s `unlock`) and at an optimistic or
  regular confirmation with a result (`optimistic` and `regular` store the new locks followed by `AC.live`).
  Every rule reads the locks through `AC.live`, which projects each live lock to its deepest ancestor in
  `AC.domain`; the anchor and veto read that projection. Stock Goldilocks uses the same rule through `liveLocks`
  (`specs/goldilocks/tex/goldilocks-spec.tex` §"Locks"). ePBS differs in three ways (spec §"Confirmation"):
  (a) the domain of a FULL node requires its payload to be ready (`ReadyPayload` over the held envelopes and
  receipt stamps), while stock's viable tree holds no payloads; (b) `optimistic` and `regular` store a new lock
  unprojected, while stock projects new locks too; (c) a lock names a refined node, a root and a payload status,
  not a root. No valid run has a FULL lock whose payload the node lacks: only votes that the node has resolved
  write a lock, a vote through a FULL node resolves only with its envelope held, and a node never drops an
  envelope. So (a) never lowers a lock for a missing payload. The effect of (b) that remains is on a lock written
  for a node outside the viable tree: it reads at full depth if that branch becomes viable again, while stock
  keeps the ancestor. No recorded reason. The test `live_full_lock_returns_after_envelope`
  (`ConsensusLeanTest/EpbsGoldilocks/LockReadTime`) starts from a state that no valid run reaches.
- **Authentic votes are relayed before any pool cap.** Ingest relays every authentic network AC original (HEAD,
  PTC, bid, envelope) when it first sees it, before the pool decides whether to admit it, so a ballot over the
  two-per-signer cap or expired is still relayed (`Family.ingest`, spec §"Votes and views"). Stock forwards only
  fresh pool admissions. No recorded reason: the old one, that AC originals stay among the seen signed parts an honest
  proposal carries, no longer applies, since a proposal carries only its contents.
- **`seen` survives a restart.** A restart clears the pending and inbox queues and both vote pools but keeps
  `seen` (`epbsFamily`'s `restart`), so a ballot redelivered after a restart is ignored (spec §"Restart": replaying
  a seen packet cannot resurrect a ballot). Stock readmits it. No recorded reason; only a node that has not yet
  rejoined is affected.
- **Declarations merge only from a unique proposal, and an older split needs a FULL majority.** A voter merges
  declared names only from a unique admitted proposal: two distinct contents signed by the slot's proposer
  disable merging, also when the second is still waiting for its parent (spec §"Schedule", §"Votes and views");
  Goldilocks tests only the blocks of the tree. From `s + 2` on, if both statuses of a split
  are in the walk domain, FULL needs a score strictly above half the participants and at least EMPTY's;
  otherwise EMPTY (spec §"Fork choice"). Both rules are kept as chosen for this model.
- **Genesis EMPTY can be locked.** The regular slow and fast tests exclude only genesis PENDING, so they can lock
  genesis EMPTY (spec §"Confirmation"); stock excludes genesis. Kept as chosen for this model.
- **Messages carry only what they need.** An honest HEAD, PTC or envelope message, bid or FG attestation
  carries nothing (`Wire.acObj`, `Wire.attObj`), and only that canonical form gets an AC or FG call. A
  block carries exactly its contents (`Wire.carried`): the parent's binding envelope when it binds the
  parent FULL, the canonical objects of its attestations, the external bid, and the HEAD votes its
  payment evidence names, each certificate's votes sorted by `ballotKey` (within the certificate, not
  across the block). Anything else, missing or extra, refuses the block.
  Reason: a message that carries the sender's signed history nests every earlier message and can hide
  missing delivery steps; stock Goldilocks votes and blocks carry the same minimum (`voteObj`,
  `payloadObjs`). `IsFGAttObj` and `conflicts` still read wrapped attestations, so wrapping a
  conflicting attestation does not escape accountability.
  Visible effects beyond the size of the messages: a lone attestation is bounded only by
  `SlowWithin` with the contract's `slowDelay`, unless it travels with an AC object or in a block; a wrapped conflicting attestation counts as
  evidence at the node where it arrives, but that node does not pass it on; and since a later message no
  longer carries the history, nodes can disagree for longer on whether a faulty proposer equivocated.
  Under these rules `AlignedStart`'s `seen` clause (every signed object in one ready node's `seen` is in
  the other's) promises little. A signed object recorded even though refused can keep `AlignedStart` false at
  later slots: it suffices that two nodes are ready at slot start, the first has recorded it by `t−ΔAC−1` and
  the second still lacks it at `t−1`. So G1 and G3, which assume it, promise little until the clause is
  restricted to objects the node handled. Whoever revives payments must restrict it first.
- **A FULL child carries its parent's binding envelope, and it must bind.** The carried envelope must
  `Binds` the parent block once the parent is held, signer and slot included. Two cases stay apart. A
  malformed carriage (an object missing or extra, or an envelope of the wrong root or payload) is never
  queued; it refuses the block at once. A well-shaped envelope with the wrong signer or slot can be
  queued while the parent is missing, and the block is refused at the retry once the parent is held.
  A FULL binding of genesis has no valid carriage, since genesis has no payload (a genesis envelope is
  never stored, so such a block could never become ready). Reason: a FULL child that is otherwise
  admissible and within its window then needs no separate delivery of the envelope wherever its parent
  is held (future-slot blocks, duplicates and blocks the FG refuses are still turned away), and every
  admitted FULL child brings an envelope that binds its parent. Under partial synchrony the envelope's own honest sends would reach a
  late waker anyway; carrying it is a first-copy choice, not a liveness requirement.
- **Contents before the block, and deferral.** ePBS processes a delivery's carried objects before the
  object that carries them (reverse preorder) and defers a block for a missing parent or parent envelope;
  stock processes in preorder, stops at a refused block, and has no queue. Reason: a FULL-binding block
  carries its parent's binding envelope; processed block-first, such a block would be deferred for that
  envelope with the copy it carries unprocessed, and would wait for a second copy. Contents first admits
  it, when it is otherwise admissible and within its window. A block whose carriage is absent or
  malformed is refused, never queued. Refusing a block whose
  parent is missing would lose it for good at a node that stays awake: its one receipt is consumed, and
  partial synchrony owes it no second copy.
- **Declared HEAD names.** ePBS admits a block whatever names it declares and keeps only previous-slot
  names; a name counts only if it is pool-held or its signer's equivocation pair is held, and after two
  merged names for one signer, further names add no direct or wildcard weight for that signer. Stock
  refuses a block whose declared names are of another slot, duplicated, outside the support order, or more
  than two per validator (`Goldilocks/Spec/AC/Views.lean`, `validPayload`). Refusing the whole block is not
  neutral: it would also change the unique-proposal merge, the tree and every count that reads the block.
- **The fast increment is a parameter of its own**, `EpbsParams.c ≥ 2`, as `Setup.c` is in Goldilocks. The increment
  of a node's fast-lock expiry and the FG delay in slots (`fgSlots`) are different quantities. No upper bound is
  needed, because `fastExpiry` caps each fast lock's expiry at `s + k`. With `c = 1` and no live fast lock of an
  earlier slot, regular confirmation of slot `s` would write a fast lock at `t_{s+1} + 2Δ` with expiry `s + 1`.
  It would no longer be live for the votes of slot `s + 2` or for the FG source reads in that slot, the last slot
  in which a fast lock of slot `s` is eligible as an FG source.
- **The FG quorum rule is a parameter, and the headline names the stock rule.** `EpbsParams.quorum` is
  the FG quorum rule at the run's FG parameters; `clock` applies it, and it weights FG votes only (the HEAD
  and PTC committees and the release and payment counts keep their own counts). It defaults to the stock
  rule, but `EpbsCorrect` states its premise `∀ gp, ep.quorum gp = .stock gp.n gp.hn`, so no
  certified claim rests on the default. The premise ranges over every `gp`, including FG parameters
  `clock` never supplies; that is stronger than the runs need, and it matches the stock headline's form.

## Final liveness

- **Final recurrence is a good window every `X` slots.** The final pattern is a bounded window of honest ready
  proposers with a fixed internal span, repeated with any outer gap `X` that `DeepAdmits` allows (every
  `X ≥ 1` with deep sources off; `.recur`). `δ_t` may depend on the
  internal span, never on `X`; no local parameter may silently depend on `X`.
- **Leaders that come in time.** The healthy proofs take `HealthyAssumptions`
  (`Lemmas/Obligations/HealthyAssumptions`): how long a vote takes (`c = finalSlots`) and a final pattern whose honest
  leaders come in time for `c` and `δ_t` (`TimelyLeaders`, `Milestones/TimelyLeaders`). Two steps of at least `c` slots
  lead from the first leader to a slot `m`, and for every slot `e` up to `m` there is a leader `a ≥ e` and a leader
  `b ≥ a + c` with `b < e + δ_t`. So a height entered at `e` gets its votes before it can time out, and the window may be
  longer than the timeout. The healing proof needs `δ_t ≥ 6` besides, for the heal number.
- **Two patterns.** The four leaders `[0, c, 2c, 3c]` come in time for `2c ≤ δ_t` (`VoteTiming.four`). Leaders at most
  `g` slots apart up to `c`, repeated at `c` and at `2c` with a last one at `3c`, come in time for `c + g ≤ δ_t`
  (`VoteTiming.repeating`). None of the repeated leaders may be in slot `c − 1`: at the end of the window that is slot
  `3c − 1`, which the window leaves out (below). At `c = 10`: `δ_t = 20` with the four leaders, `δ_t = 16` with the
  seven at `0, 6, 10, 16, 20, 26, 30`. The certified statement is the first pattern, `finalWindow A = [0, c, 2c, 3c]` with
  `2·finalSlots ≤ δ_t` (`ContractAssumptions`, `ContractAssumptions.healthy`). With signing and
  release gaps 0, `c = fgSlots`: at `fgSlots = 2` its window is `[0, 2, 4, 6]`.
- **Leaders in any slots.** The final ledger needs no fixed pattern: `LedInTime` asks that every `X` slots have a start
  from which the honest leaders of the next `L` slots, wherever they are, come in time
  (`goldilocks_finalLive_of_ledInTime`). This is the premise for leaders drawn at random. A recurring pattern that
  comes in time is a case of it (`PatternRecurrence.ledInTime`), and the proof reads only `LedInTime`.
- **ePBS.** The ePBS proofs use the same window (`RunLedInTime`, `Lemmas/RegimeStatements`). Healing needs
  `c ≤ δ_t` and `δ_t ≥ 6` (`HealTimeout`), and the guarantees with the four leaders hold for `2c ≤ δ_t` (`healthyCorrect`),
  while the certified statement asks for `3c ≤ δ_t`. `finalLive_of_ledInTime` is the final ledger when leaders
  come in time and good slots recur: the first slot of a window needs an honest leader, a leader directly before the
  last slot does not count, and the others may be anywhere. At `fgSlots = 2` the two bounds are the same.
  **Not covered: validators that vote once per round.** The ePBS model has no such schedule. Every validator
  reports at every slot's close, so `c = fgSlots` counts only the delivery of a vote, and nothing here is proved for a
  vote that also waits for its validator's turn.
- **Two leaders in the last two slots.** The window leaves out a leader at `span − 1`: the run may end one delay after
  the last slot, before both proposals are on one chain.
- **Coverage.** The window coverage comes from the anchor route (`cacheCoverage_of_timelyLeaders_upTo_at`,
  `Lemmas/Growing/Obligations/Healthy/WindowAnchorRoute`): honest proposers only at the leader slots, and an anchor step
  between any two of them that are `c` slots apart. `δ_t` is a fixed constant, independent of `X`; tolerance keeps
  `X = span + 2` as an existential witness only, and every leaf stays valid for every admitted `X`. The row delay
  enters only through the rise timeout `6Δ + ΔF ≤ 4Δ·δ_t`, paid by `c < δ_t`; the transport runs at the
  contract's slow delay `slowDur (K S A)` (`FinalQueryAt.hsSharedUpTo_at`).
- **The good window requires inclusion only of current-entry attestations.** P5 of `Store.GoodWindow` (`Store.HonestProposal`
  and its growing copy) asks the honest proposal to include the pooled attestations for its parent's current entry
  (its height and entry, target or timeout), not every pooled attestation valid against the parent's state (CLAIMS
  P5, `proposal_attestations`). No FG liveness lemma uses the older votes that `valid_attestation` also accepts (a
  lower height with the pending finality pair): every pair a lemma finalizes is finalized through the finality
  pair of the current entry's target attestations.
  So G1.6–G1.8 are stronger, and the statement shows that liveness does
  not need old votes. C1.2's conclusion, a literal good window, is weaker in that field alone; the composition still
  proves it from `proposal_attestations`, and every consumer builds against the narrower field.

## Trusted surface and Challenge scope

- **Challenge declares seven statements**: the headlines `GoldilocksCorrect` and `EpbsCorrect` with a fixed validator set,
  `GoldilocksRegimesOccur` and `EpbsRegimesOccur`, `CutShort`, and in a last section of their own `GoldilocksDynamicCorrect` and
  `EpbsDynamicCorrect`, for a validator set that changes. Every closed
  `Prop` of a module in `milestone_statements_modules` is a root, and there is no other.
  The review statements of `Milestones/Review` (`ObligationsSufficient`, `RegimesRealizable`,
  `LogFaithful`, `HeldIffServed`) are proved in `Solution` and pinned by `ConsensusLeanTest/ReviewAxioms`, but are not
  roots and not trusted surface: a reader of a headline does not need them. The other ePBS claims (G4(b), G4(c), G5, economics) stay proved
  lemmas.
  Reason: keep the trusted surface to the generic definition
  of a correct protocol and the headlines. The Goldilocks milestones (`MeetsObligations`, M₁, FGStore, ACBase, ACSteps, Compose, Persist, Regimes,
  Service, Healing) and the other ePBS milestones are means to the headlines, not claims a reviewer must read.
  - They stay proved and built as ordinary lemmas, but are not comparator roots and not trusted: their statement
    modules, and every declaration of the instance Spec that only they reach (a compiled walk of the statement
    closure of the certified statements, types and definition bodies, not proofs), live with unchanged names and bodies in
    the untrusted `Instances/Goldilocks/Milestones/` and `Instances/EpbsGoldilocks/Milestones/` layer families.
    They mirror the Spec/Statements sub-layers, so the allow matrix carries over; they allow `@[expose]` (the
    statements are unfolded by their proofs and tests) and no `sorry`, which is why they are not `Lemmas`.
  - What the certified statements reach stays in each instance's `Spec/` and `Statements/` and in Goldilocks' `Family.lean`, protected; a
    `protected` layer may import only trusted and protected layers (check-boundaries.py), so that closure cannot
    reach Milestones.
  - The milestones stay gated: `ConsensusLeanTest/MilestoneAxioms.lean` states and axiom-pins each, and check.sh
    step 3b audits every declaration of the library. Their mapping rows read
    "proved (lemma)".
- **`MeetsObligations` is proved, not certified.** It says that the node, written as a chain shape, meets the obligations of
  a chain shape. By itself it does not say that Goldilocks is correct: that step is `Review.ObligationsSufficient`. The
  headline states correctness directly, on runs with forged signatures too, and needs neither statement, so certifying
  `MeetsObligations` would only add the chain shapes, the systems and their regimes to what a reader must check. The proof
  of the headline still goes through it, and `ConsensusLeanTest/MilestoneAxioms.lean` pins its type and axioms.
- **The headline is stated for growing faults.** No constant-fault form of `GoldilocksCorrect` or `MeetsObligations` is
  stated, and the realizability witness of `MeetsObligations` reads that statement directly.
- **`AsChainShape` keeps its `stock` defaults.** The API of `Spec/Engine` and `Milestones/AsChainShape` defaults its vote binding to
  `stock` at its optional vote-binding parameters (the section variables of `Spec/Engine/{Wire,Node}` and of `AsChainShape`, and the
  named defaults). The certified statements state their binding
  explicitly (`goldilocksFamily S`, for every `S : Setup` with the stock quorum rule), so the reviewed roots carry the
  arbitrary-binding result; the explicit binding protects those roots, not an arbitrary caller that omits the binding. No change to the defaults
  is planned: removing them is a separate trusted API migration that needs maintainer approval.
- **The headline statement `GoldilocksCorrect`** is certified: for every setup
  with the stock quorum rule, the Goldilocks family is always correct and is correct when sleepy, at the numbers of
  `goldilocksSleepyAdvert S`, and for every assumption set it has the optimal fault-tolerance fractions and is correct
  when healthy, at the numbers of `goldilocksAdvert A`. The healthy guarantees come from `MeetsObligations` and
  `Review.ObligationsSufficient`; the guarantees on every run are proved from the rules of a run (`Proofs/Always`), and
  the sleepy ones without a timing assumption (`Lemmas/Growing/Obligations/SleepyRows`). The headline states correctness
  and optimality in one place, so a reader need not compose statements.
- **The statements about a changing validator set name no Goldilocks node.** `Spec/Dynamic/Correct` reads a protocol only
  through a `SetView`: the steps that it takes by counting finality votes, and the sets that decide each step. The steps
  are needed. A view of the sets alone cannot say when a set was last used, so a validator that has exited would be
  charged forever. With blocks as steps, the healthy assumption is the one of the older, Goldilocks-specific statement
  (`Milestones/TableRule/Statement`), and Lean proves the two equivalent (`Lemmas/TableRule/View`).
- **Three facts about blocks are proved but not certified**, because the generic statement knows no blocks and no
  guarantee about the ledgers needs them: an honest proposer includes only requests that it received; a final read
  contains every transaction of the finalized blocks and, in Goldilocks, nothing else; and no block takes a change of the
  set back. For Goldilocks the older headline `GoldilocksDynastyCorrect` states them. For ePBS
  `EpbsBlockFacts` states the last two (`Milestones/TableRule/Epbs`). The first does not hold there: the input of a block
  is the payload that it builds on, so an honest proposer passes on requests that it may never have received.
- **Static correctness stands on its own.** No static module may import a module about a changing set
  (`[[independence]]` in `scripts/boundaries.toml`), and `Challenge` states the two kinds in separate sections. `Solution`
  imports both, because it proves every certified statement. The older dynasty statements read the property table
  `RunTable` (`Milestones/TableRule/RunTable`), which no certified statement uses; `RunTable.of_groups` derives it from
  `AlwaysRun`, `SleepyRun` and `HealthyRun` on every run without a forged signature.
- **Non-framing is the protocol's obligation; the engine has no slashing protection.** `releaseAll` checks only
  carried objects. `ShapeObligations` requires `GuardIdleAlways F`:
  on every valid run of the compiled family no candidate fails `protects` (`Run.GuardIdle`, `Milestones/Guard`),
  so honest code never signs an object that conflicts with itself or with an own-signed object its node has seen;
  `sysOf_nonFraming` derives the `nonFraming` row from it. The statement speaks of candidates before release, since
  a statement about released objects would hold by an engine filter alone. The obligation is a property
  of honest code, not of the environment point.
  `RegimesRealizable` needs no such premise: realizability asks for no conviction-free
  run (`coverage` no longer states one). Goldilocks discharges the obligation with `Simulation.guardIdle` (the FG
  record `Λ`, G0.5), so `GoldilocksCorrect` needs no separate guard conjunct. This removes the earlier model
  adequacy assumption that the deployed client implements persistent slashing protection.
- **The full endpoint subsumes the interim outage and sleepy statements.** `MeetsObligations` covers
  `goldilocks S` at every `Setup`, at the same obligations contract, with no
  added hypotheses. Its `ShapeClaimsAt` fields `persists`, `sleepySafe` and `sleepyLive` retain the
  complete outage and sleepy claims, so the separate comparator roots and their forwarding proofs
  are removed. This is subsumption, not equivalence of those rows to the full endpoint.
  The committee-native regimes retain population and selected-committee participation; sleepy
  liveness retains whole-run proposer progress. The proper-subset binding
  `AsChainShape.Regression.committeeOne` and its clean outage and sleepy witnesses remain
  (`Obligations.Test.Contract.goldilocks_committeeOne`, `committeeOne_outage_witness`,
  `committeeOne_sleepy_witness`): no wrapper deletion weakens their nonvacuity coverage.
- **The simulation interface and canonical trace are proof-side.** The Refinement simulation interface and the
  canonical trace construction are in the non-exposed `Lemmas/Simulation/{Interface,TraceDefs}`, with
  characterising lemmas for proof consumers; the digest adapter `dgOf` and the delivery relation `DeliverSeq` sit
  beside their only users there. Collision transport still targets the trace constructed from the engine run. The
  endpoint proof uses the construction and is axiom-audited; it is not material the endpoint's statement reader must
  trust. The milestone statements and this interface are placed differently on purpose: redoing the milestone
  modules with characterising lemmas would be a large diff for no gain in review surface.
- **Protocol instance files are trusted.** Every protocol instance's `Spec` and `Statements`, and Goldilocks' `Family.lean`,
  are in `trusted_paths`, and their layers are `protected`, so check-boundaries.py requires them to be covered.
  The instances are Goldilocks and EpbsGoldilocks. The statements about changing
  validator sets (`Spec/Dynamic`, `Instances/Goldilocks/{TableRule,DynastyRule}` and
  `Instances/EpbsGoldilocks/{TableHost,DynastyCorrect}`) are protected the same way, and no static layer imports them.
- **Slow messages are protocol-neutral.** The generic model has one delay bound and one class of messages that may
  arrive late (`Protocol.slow`), which a protocol fills with any message kind. With the default, a protocol has none.
- **The Shape examples are tests.** `ConsensusLeanTest/Shape/{Bft,Tendermint}` write the timing contract of a final-only
  protocol and check that it fits and tolerates faults. They are no protocol instances.
  `Blocks.Pattern.range` and the `Recurrence.BadSlotSlack` decidability instance are in `Milestones/Progress`,
  since `Lemmas/Blocks/Facts` and the tests use them too.
- **As much as possible stays off the trusted surface**: a definition that no Challenge statement needs moves to an
  untrusted layer, keeping its name and body.

## Repository, toolchain and trust checks

### Foundations

- **Own repository**, Lean and Mathlib v4.35.0. License Apache-2.0, as the Verified-zkEVM Lean libraries (ArkLib,
  CompPoly, VCVio) and Mathlib; vendored copies keep their own licences.
- **Rules about the project's structure rest on external precedent**, not on the authors' own projects.
- **One certified library** `ConsensusLean`, with layers as module prefixes and a source-level boundary checker
  with one configuration (`scripts/boundaries.toml`) instead of Mathlib's `directoryDependency`.
- **`import all` only in tests.** Whole-file `@[expose]` in Spec and Statements (and the Milestones layers); none in
  Lemmas, Proofs and `Main`, so a proof edit rebuilds one module.
- **No proof debt on `main`**: no `sorry` and no axiom, because step 3b audits every declaration of the library
  when its gate runs; kernel replay and the comparator run nightly and at milestone acceptance.
- **Depth, cones and critical path are reports, not gates**; the one-module rebuild property is a canary; chains
  are allowed inside a milestone.
- **A light roadmap with checked names** (`docs/roadmap.md`) rather than a blueprint; leanblueprint becomes worth it
  with a second instance or outside contributors. The Spec package split waits for reuse outside the project.

### Checks

- **Trust checks reuse existing tools** (EthLib check-decls, leanchecker, `#guard_msgs` axiom pins, `lake check`,
  `lake comparator`, axiom-audit) with thin glue; a home-grown checker was abandoned. turbo-lean is optional, for
  per-declaration re-checks only. `lake check` and the comparator run in a bubblewrap sandbox, which is installed
  where the full checks run (the `full` workflow and the development setup); without it they are skipped and
  listed as CI-only.
- **CI is GitHub Actions.** `check` (`.github/workflows/ci.yml`) runs the fast tier and the review boundary on
  every pull request and every push to `main`; `full` (`full.yml`) runs the full tier nightly, on
  `milestone*`/`release*` tags and on demand. Green CI is the GitHub check of the commit; full-tier certification
  is a passing `full` run of the named commit. Reason: the standard public runners are free for a public
  repository, and a fresh hosted runner is the sandbox for a head's code. PRs run on `pull_request` (never
  `pull_request_target`) with a read-only token and no secrets.
- **Commit emails are checked against a public allowlist.** `scripts/check-commit-emails.py` checks the author,
  committer and `Co-authored-by:` addresses of every new commit against `scripts/commit-emails.toml` (GitHub
  `users.noreply.github.com` addresses and the named service identities); it runs in `check` on every PR and main
  push and in `scripts/push-main.sh` before the push, and a failure names the commit and field, never the address.
  Reason: no private address is ever written to the repository or a log. CI detects an upload after the fact;
  push-main stops a landing before it.
- **Declarations a pinned downstream consumer names are kept.** A declaration that a pinned downstream consumer
  names directly carries the docstring note "Kept for a downstream consumer.", whether or not this repository
  also uses it. Its transitive dependencies stay protected through the consumer's elaborated closure without a
  note: a deletion sweep checks that closure before it removes a declaration that is unused here. The protection
  is the elaborated closure, not the presence or absence of a note.
- **Trusted-surface changes are recorded, not gated.** Every non-merge commit that touches a path of
  `trusted_paths` carries a line `Trusted-surface: <what changes and why>`, checked by `scripts/review-boundary.sh`.
  Reason: there are no review gates; the line keeps every trusted change visible and is machine-checked.
- **There is no `.github/CODEOWNERS`**: Code Owner review would be a review gate.

## Open questions

- **All-occurrences provenance.** Collision transport targets the constructed trace; provenance over all
  occurrences, including refused calls and non-honest nodes, is not stated.
- **The first part of claims HS.3** (§"Goldilocks model choices", "Unlocking is frame-dependent"): neither a proof nor a
  counterexample is known.
- **Contracts whose numbers depend on the run's delays**, rather than fixed `ΔAC`-coefficients, are deferred.
