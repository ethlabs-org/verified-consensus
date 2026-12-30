# Goldilocks mapping

From the Goldilocks references to the Lean definitions, milestones and names (one mapping
file per instance). Every Lean name here is fully qualified (namespace `Consensus`) and must be listed in
`ConsensusLeanTest/Index.lean`, whose build checks that it exists (check.sh step 12).

## Review path

To check a claim: find its node in CLAIMS (its §"Lean status" names the Lean statement and its status), read the
statement, then its row and modelling notes in the section below. Challenge certifies two Goldilocks statements for a fixed validator set: the
headline `GoldilocksCorrect` and its regimes `GoldilocksRegimesOccur`, both at every vote
binding (`ConsensusLean/Instances/Goldilocks/Statements/Correct`; trusted surface, protected snapshots). The
comparator checks that `Solution.lean` proves them, by `Slots/Certified` and `Slots/CertifiedOccurs` of the layers. For a validator set that changes by dynasties it certifies
`GoldilocksDynamicCorrect` (`ConsensusLean/Instances/Goldilocks/DynastyRule/Dynamic`), proved by
`Slots/CertifiedDynamic` of the layers.
The other finished milestones are proved lemmas (`docs/decisions.md` §"Trusted surface and Challenge scope"):
their statements are under `ConsensusLean/Instances/Goldilocks/Milestones/Statements/` or, for the shared
FG and Compose/AnyAC blocks, `ConsensusLean/ProtocolBlocks/Milestones/Statements/` (not on the trusted surface), and
`ConsensusLeanTest/MilestoneAxioms.lean` proves each by its `Proofs/<M>/Main.lean` and pins its axioms. Every other
statement (including the refinement interface) has its status in `docs/roadmap.md`.

**Claims nodes without a Lean statement of their own.** They stay paper claims, because no proof in the library needs
them as stated: A1.1–A1.9 (of A1.5 a part is proved), C1.1 (its premises have Lean names below), C1.2, C1.3, O.1, H.1–H.4, HR.1–HR.5,
HS.0–HS.5, R.1 and R.3–R.6. The certified headline covers what R.1 and R.3–R.5 are for, by another route. The sections
below still define the vocabulary of these nodes that other proofs use.

Common and Frame claims are proof-side definitions in `Lemmas/Common/Claims` and
`Lemmas/AC/FrameClaims`, outside the trusted surface and `Challenge`. The latter also owns the frame-sequence vocabulary, not needed by any milestone statement.

| Statement | Module | CLAIMS nodes | Section | Status |
|---|---|---|---|---|
| `Consensus.Goldilocks.FG.FGSafety` | `ProtocolBlocks/Milestones/Statements/FGSafety` | G0.2 (part), G0.5, G0.8–G0.10, G1.1, G1.3 | First slice | proved (lemma) |
| `Consensus.Goldilocks.Store.FGStoreLocal` | `ProtocolBlocks/Milestones/Statements/FGStore/Local` | F.2 (store), G0.1 (store), G0.2 (c), (h), G0.3, G0.3 (frame) at the store, G0.4 (height), C0.2 (`Σ`) | FGStore | proved (lemma) |
| `Consensus.Goldilocks.Store.Growing.FGStoreTrace` | `ProtocolBlocks/Milestones/Statements/FGStore/Growing` | G1.4, G1.10 (core), under growing faults | FGStore | proved (lemma) |
| `Consensus.Goldilocks.Store.Growing.FGStoreService` | `ProtocolBlocks/Milestones/Statements/FGStore/Growing` | G1.6, G1.7, G1.8 under growing faults (G1.9 (a) is a lemma, G1.9 (b) is `Healing.Growing.CacheAcceptance`) | FGStore | proved (lemma) |
| `Consensus.Goldilocks.AC.ACBase`, `Consensus.Goldilocks.LocalRunReachable` | `Milestones/Statements/AC/Base` | F.1, A0.1–A0.9 (the trace contract is not a node) | ACBase | proved (lemma) |
| `Consensus.Goldilocks.Compose.ComposeInterfaceStatements` | `ProtocolBlocks/Milestones/Statements/Compose/Interface` | C0.1 at the AC; A0.6, A0.9 consequences; C0.5 (c) | Compose/AnyAC | proved (lemma) |
| `Consensus.Goldilocks.Compose.ComposeNodeStatements` | `ProtocolBlocks/Milestones/Statements/Compose/Node` | C0.1–C0.5 at the node | Compose/AnyAC | proved (lemma) |
| `Consensus.Goldilocks.Compose.EventOrder`, `Consensus.Goldilocks.Compose.ReadyImpliesJoined` and the six other run statements (the projections) | `Milestones/Statements/Compose/Run` | F.5 (run), F.4, C0.5 | Persist | proved (lemma) |
| `Consensus.Goldilocks.Regimes.Growing.always_statements` (the six growing rows of `Milestones/Statements/Regimes/Growing`) | `Milestones/Statements/Regimes/Growing` | R.7, R.8 | Regimes | proved (lemma) |
| `Consensus.Layers.Slots.TodayRun.early_inclusion` | `layers/ConsensusLeanLayers/Slots/EarlyInclusion` | OI, optimistic inclusion with an adversary of at most a quarter of the committee (not certified) | Regimes | proved (layers) |
| `Consensus.Goldilocks.GoldilocksCorrect` (always, when sleepy, when healthy) | `Statements/Correct` | CLAIMS §"The certified rows"; proved from the layered model (`layers/CERTIFIED.md`), the sleepy ones for every setup, those on every run from the rules of a run | Obligations | proved in Solution |
| `Consensus.Goldilocks.GoldilocksRegimesOccur` | `Statements/Correct` | CLAIMS §"The certified rows"; the sleepy and outage regimes for every setup, the healthy one for every assumption set; from `RegimesRealizable`, the outage fields from the runs of `Proofs/RegimesRealizable/LateOutage` (`Consensus.OutagesOccur`) | Obligations | proved in Solution |
| `Consensus.Goldilocks.GoldilocksDynamicCorrect` | `DynastyRule/Dynamic` | none (a changing validator set) | — | proved in Solution |

The headline does not assume that cryptography holds. On every run that follows the schedule, the sleep rules and an
admissible selection, each guarantee holds or names the failure that lifts it: a signature forged
(`Consensus.Model.Run.Forgery`), or two observed items with one hash. The guarantees on every run lose less than the ones
under the regimes: nesting, final monotonicity and no repeated transaction have no such failure, and a forgery lifts
non-framing only for the validator whose signature was forged. Selection is external data fixed before execution, and
nodes discard what unselected keys sign; that check is assumed exact. This is a deterministic statement about each run,
not a probability bound or a proof of concrete cryptographic security.

Changes to a transcribed claim are recorded in the rows they change and in `docs/decisions.md`
§"Goldilocks model choices".

## References

The live spec is in this repository at [`specs/goldilocks/tex/`](../specs/goldilocks/tex/), edited here; it
is the reference for every section below. File names below (`shared/fg.tex`, `composition.tex`, …) are relative to that folder.

| Id | Document | Role |
|---|---|---|
| SPEC | [`goldilocks-spec.tex`](../specs/goldilocks/tex/goldilocks-spec.tex) | the current Goldilocks spec (with loose BJ and weakened E1) |
| CLAIMS | [`goldilocks-claims.tex`](../specs/goldilocks/tex/goldilocks-claims.tex) | the claims and proof DAG that the instance statements transcribe; §"Lean status" lists every node's statement and status |

## First slice

Milestone `M₁` (FG safety) is about the pure FG: chains, chain
states and the client. Its run-level nodes are in later sections (G0.3, G0.4 (height), G1.4: FGStore; C0.2: FGStore and
Compose/AnyAC; G0.6 is now C0.3: Compose/AnyAC; G1.5: Simulation).

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC `shared/fg.tex` §Attestations and chain state; parameters | FG parameters, the quorum rule (stock: `q = ⌈2n/3⌉` signers) | — | `Consensus.Goldilocks.FG.FGParams`, `Consensus.Goldilocks.FG.QuorumRule`, `Consensus.Goldilocks.FG.QuorumRule.stock`, `Consensus.Goldilocks.FG.FGParams.q` |
| — | SPEC `shared/fg.tex` attestation, chain state, `previous_height_justified` | attestation, FG view of a block, chain state | — | `Consensus.Goldilocks.FG.Att`, `Consensus.Goldilocks.FG.FGBlock`, `Consensus.Goldilocks.FG.ChainState`, `Consensus.Goldilocks.FG.ChainState.previousHeightJustified` |
| — | SPEC `shared/fg.tex` Figure "FG: state transition" (loose BJ gate) | `valid_attestation`, `process_attestation`, `process_height_events`, `state_transition` (without SPEC's `assert B.proposer = proposer(B.slot)`: the proposer is the run law `LocalRunWith.proposerCredential`, see F.3 below and the C0.5 (b) and Admissibility notes), the chain fold | — | `Consensus.Goldilocks.FG.Att.WellFormed`, `Consensus.Goldilocks.FG.ChainState.validAtt`, `Consensus.Goldilocks.FG.ChainState.processAtt`, `Consensus.Goldilocks.FG.QuorumStep.heightEvents`, `Consensus.Goldilocks.FG.FGParams.stateTransition`, `Consensus.Goldilocks.FG.FGParams.chainState` |
| — | SPEC `shared/fg.tex` §Validator client (entry-state read, set-valued timeouts, lock-first `height_pair`) | record, `permits`, `finality_pair`, `height_pair`, `create_attestation`, a client run | — | `Consensus.Goldilocks.FG.Record`, `Consensus.Goldilocks.FG.Record.createAtt`, `Consensus.Goldilocks.FG.Record.run` |
| — | SPEC `shared/fg.tex` §Slashing conditions (weakened E1) | E1, E2, slashable | — | `Consensus.Goldilocks.FG.slashable` |
| G1.1 | CLAIMS G1.1 | quorum intersection | `M₁` | `Consensus.Goldilocks.FG.QuorumIntersection` |
| G0.2 | CLAIMS G0.2 (a), (c) part, (d); (e) is the definition of the pending pair | chain-state invariants | `M₁` | `Consensus.Goldilocks.FG.ChainInvariants` |
| G0.2 | CLAIMS G0.2 (b), (h), (i) | height step, entry constancy | `M₁` | `Consensus.Goldilocks.FG.HeightStep` |
| G0.8 | CLAIMS G0.8 | finality before the gate | `M₁` | `Consensus.Goldilocks.FG.FinalityBeforeGate` |
| G0.9 | CLAIMS G0.9 | retention | `M₁` | `Consensus.Goldilocks.FG.Retention` |
| G0.10 | CLAIMS G0.10 | aggregation | `M₁` | `Consensus.Goldilocks.FG.Aggregation` |
| G0.5 | CLAIMS G0.5 | client safety | `M₁` | `Consensus.Goldilocks.FG.ClientSafety` |
| G1.3 | CLAIMS G1.3 (G1.2 is its proof's core lemma) | accountable safety, chain level | `M₁` | `Consensus.Goldilocks.FG.AccountableSafety` |
| — | the milestone | all of the above | `M₁` | `Consensus.Goldilocks.FG.FGSafety` |

Not transcribed in `M₁`: G0.2 (f), (g) (quorum witnesses on the chain; used inside the G1.3 proof) and (c)'s
`F ⪯ J ⪯ T_h ⪯ L` with the entry blocks (they need parent links, which `FGBlock` lists leave implicit), G0.7 (a)
(it restates the definition), (b) (target bits persist while the height is current: not covered, `HeightStep` says nothing of the
target bits; deferred) and (c) (argued on paper only, since no proof needs it), F.1–F.4 (schedule,
tree, digests, readiness: run-level or generic). Witnesses in `ConsensusLeanTest/Goldilocks/FG/Statements.lean`, labelled by kind there: (a) `conflicting_finalizations`; (b)
`oneValidator_finalizes`, `previousHeightJustified_entry_after_justification`, `gate_keeps_target_quorum`; and the retention limit
witness `window_drops_unfinalized` (the window drops an unfinalized pair).

Simulation obligations recorded for the run-level milestone: the client's input `(h_c, T_c)` is read as `(σe.h,
σe.Th)` of the entry state `σe = Σ.σ[T_c]` (true because the entry block's own state has `Th = T_c`,
`HeightStep`); `h_c = ⊥` (no source) is modelled by omitting the input; `Att.WellFormed` (`h ≥ 1`; a finality pair
has `h_f < h`) is the form that fg.tex §Attestations gives every attestation, which composition §Blocks checks on
the wire for every attestation a block carries, folded into `stateTransition`; `valid_attestation` alone does not
imply it (an attestation that names the chain's own entry with a finality pair at `h_f ≥ h` passes its first
branch), and a block that fails it is refused here where the node drops it before `fg_on_block`, the same outcome
(the run level shows that the handlers' checks give it); the fold has no duplicate-root check (`fg_on_block`), so
roots of a chain need not be distinct at this level; digests map to roots (NoColl).

## Common and Frame (shared base of FGStore and ACBase)

One section per Goldilocks milestone follows (Common/Frame, then FGStore, ACBase, AC steps, Compose/AnyAC, Persist,
Service, Healing, Regimes, AsChainShape/Simulation/Obligations); a milestone's statements change edits only its own section, so parallel changes do
not collide.

The statements are not a milestone of their
own: `FGStore` and `ACBase` use the underlying Spec mathematics. Their claim aliases and bundles
live in `Lemmas/Common/Claims` and `Lemmas/AC/FrameClaims`, not the protected statement inventory.

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC `shared/composition.tex` §Blocks | block (parametric in the FG and AC payloads), digest, root check | — | `Consensus.Goldilocks.Block`, `Consensus.Goldilocks.Digest`, `Consensus.Goldilocks.Block.RootOk` |
| — | SPEC `shared/composition.tex` §Blocks (tree, `⪯`, compatible) | ancestry inside a set of blocks; coherent set (F.2, F.3 on a set) | — | `Consensus.Goldilocks.ParentIn`, `Consensus.Goldilocks.Anc`, `Consensus.Goldilocks.Compatible`, `Consensus.Goldilocks.Coherent` |
| — | SPEC `shared/composition.tex` §Model; `shared/fg.tex` `δ_t` | shared parameters (the network has one bound `Δ`; attestations are slow messages, owed within `Δ_F` in the healthy regime: `docs/decisions.md` §"Network and delivery"), quorum, public time, `slot(t)` | — | `Consensus.Goldilocks.Params`, `Consensus.Goldilocks.Params.q`, `Consensus.Goldilocks.Params.IsPublic`, `Consensus.Goldilocks.Params.slotOf` |
| — | SPEC `shared/composition.tex` §"The FG frame"; `goldilocks-spec.tex` `viable_ancestor` | frame, viable tree, viable ancestor, rooted tree | — | `Consensus.Goldilocks.Frame`, `Consensus.Goldilocks.Frame.viableTree`, `Consensus.Goldilocks.Frame.IsViableAncestor`, `Consensus.Goldilocks.Frame.viableAncestor`, `Consensus.Goldilocks.Frame.Rooted` |
| G0.4 (frame) | CLAIMS G0.4 (frame) | a well-formed frame | — | `Consensus.Goldilocks.FrameOK` |
| G0.3 (frame) | CLAIMS G0.3 (frame) | a frame step `⊑_B` (Spec), a frame sequence (`Lemmas/AC/FrameClaims`) | — | `Consensus.Goldilocks.FrameStep`, `Consensus.Goldilocks.FrameSeq`, `Consensus.Goldilocks.FrameSeqIn` |
| — | SPEC `shared/composition.tex` §Model (`slot(t)`) | the slot of a time | Common | `Consensus.Goldilocks.SlotOfSpec` |

Not transcribed: F.5 (schema), which is Mathlib's `WellFounded.induction`; F.2's "deepest, ties by root order"
(the AC's fork choice defines it where it is used); F.3 for any two blocks. For the blocks that honest nodes hold in a
run, `Consensus.Goldilocks.Compose.Growing.honest_blocks_coherent` proves that two blocks with one root are equal and that slots
increase along parent edges. F.3 needs valid roots and
`B.proposer = C.proposer` (the claims state both), because composition.tex
digests `(parent root, slot, input, attestations, AC payload)` without the proposer (in a run, a block delivered to an honest node has its slot's proposer by the run law
`LocalRunWith.proposerCredential`; the model's `state_transition` does not assert it, `docs/decisions.md`
§"Goldilocks model choices"); its collision-freedom is about the two blocks' contents, not the whole digest. `Block.input : Nat` is the engine's header input
(`encodeTxs mempool`), the spec's `B.input`: it is digested, compared by F.3 and `NoCollOn`, written by the proposer's tick and read by no handler
(`docs/decisions.md` §"Goldilocks model choices"). `Frame` and composition.tex both carry `F` in the frame
tuple as its sole root. `FrameOK` adds "roots injective on the tree", which
`fg_on_block`'s duplicate-root test gives. The sequence statements of G0.3 (frame) assume that the trees lie in
one coherent set `U` (at a node, the accepted tree): frames alone allow a block that left the tree to come back
under a reused root. Witnesses in `ConsensusLeanTest/Goldilocks/Frame/Statements.lean`,
all kind (a): `frameOK_Φ₀`, `step_Φ₀_Φ₁`, `step_Φ₁_Φ₂`, `seq_hyps`.

## FGStore

Part 1 (`FGStoreLocal`) is
about the FG states that the handlers reach, at one node; parts 2 (G1.4, the core of G1.10) and 3 (G1.6–G1.8,
G1.9 (a)) are over FG traces. G1.4 and G1.6–G1.8 are stated once, under growing faults; a fixed faulty set is the case
of a constant one. `Store.Growing.FGStoreTrace` bundles
G1.4 and G1.10 (core) and `Store.Growing.FGStoreService` bundles G1.6–G1.8; G1.9 (a) remains a separate per-call
lemma (`Store.CacheAcceptance`, `Store.cache_acceptance`).

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC `shared/fg.tex` §Attestations (`δ_t`, proposer, genesis) | FG parameters from the shared ones; node block; FG view; genesis | — | `Consensus.Goldilocks.Params.fg`, `Consensus.Goldilocks.NodeBlock`, `Consensus.Goldilocks.Block.fgView`, `Consensus.Goldilocks.Params.genesisBlock` |
| — | SPEC `shared/composition.tex` §State | `Σ` (tree and chain states by root), its tree, ancestry, initial state | — | `Consensus.Goldilocks.Store`, `Consensus.Goldilocks.Store.tree`, `Consensus.Goldilocks.Store.Anc`, `Consensus.Goldilocks.Store.init` |
| — | SPEC `shared/fg.tex` §Finality caches and frame | `is_viable`, `has_viable_descendant`, `fg_to_ac` (sole root `Σ.F`) | — | `Consensus.Goldilocks.Store.IsViable`, `Consensus.Goldilocks.Store.HasViableDescendant`, `Consensus.Goldilocks.Store.toFrame` |
| — | SPEC `shared/fg.tex` Figure "FG: handlers, finality caches and frame" | `fg_on_attestation`, `update_finality`, `fg_on_block`; store steps; reachable states | — | `Consensus.Goldilocks.Store.onAttestation`, `Consensus.Goldilocks.Store.addAtts`, `Consensus.Goldilocks.Store.LexLt`, `Consensus.Goldilocks.Store.updateFinality`, `Consensus.Goldilocks.Store.onBlock`, `Consensus.Goldilocks.Store.Step`, `Consensus.Goldilocks.Store.Reachable` |
| — | SPEC `shared/fg.tex` Figure "FG: handlers, finality caches and frame" | `fg_attest`, `proposal_attestations` | — | `Consensus.Goldilocks.Store.attest`, `Consensus.Goldilocks.Store.OnChain`, `Consensus.Goldilocks.Store.proposalAttestations` |
| G0.1 (store) | CLAIMS G0.1 (store) | `Σ.σ[B]` is the fold over `B`'s chain | FGStore | `Consensus.Goldilocks.Store.LinkedFromGenesis`, `Consensus.Goldilocks.Store.ChainStateOfChain` |
| F.2 | CLAIMS F.2 (at the store) | the accepted tree is coherent and rooted at genesis; it only grows | FGStore | `Consensus.Goldilocks.Store.AcceptedTree`, `Consensus.Goldilocks.Store.TreeGrows` |
| G0.3 | CLAIMS G0.3 | cache invariants | FGStore | `Consensus.Goldilocks.Store.CacheInvariants` |
| C0.2 | CLAIMS C0.2 (the `Σ` half) | the finalized tip moves only to descendants; not certified on its own: it follows from `AcceptIsFrameStep` and `TreeGrows`, and the definition is in `Lemmas/FG/Store/Frame` | FGStore | `Consensus.Goldilocks.Store.FinalizedMonotone` |
| G0.3 (frame) | CLAIMS G0.3 (frame) | an acceptance is a frame step | FGStore | `Consensus.Goldilocks.Store.AcceptIsFrameStep` |
| G0.4 (height) | CLAIMS G0.4 (height) | `fg_to_ac(Σ)` is well formed | FGStore | `Consensus.Goldilocks.Store.FrameRealization` |
| G0.2 (c), (h) | CLAIMS G0.2 (c), (h) at the store; the `M₁` refinement obligation on `(h_c, T_c)` | the entry, finalized and justified roots of `σ[B]` name accepted ancestors; the entry state has `B`'s height and entry | FGStore | `Consensus.Goldilocks.Store.EntryStateOfSource` |
| — | the bundle | all of the above | FGStore | `Consensus.Goldilocks.Store.FGStoreLocalAt`, `Consensus.Goldilocks.Store.FGStoreLocal` |
| — | CLAIMS C0.4, C0.5 (c) | FG state with the record; the execution law of an FG call; an FG trace; the FG trace contract (initial state, execution, trees in `U`, time order, signing at public times, own proposal first and from the pool, attest before receipts, unforgeability) | — | `Consensus.Goldilocks.FGState`, `Consensus.Goldilocks.FGLabel.Step`, `Consensus.Goldilocks.FGLabel.processed`, `Consensus.Goldilocks.FGTrace`, `Consensus.Goldilocks.FGTrace.SignAt`, `Consensus.Goldilocks.FGTrace.AcceptAt`, `Consensus.Goldilocks.FGTrace.ProcessAt`, `Consensus.Goldilocks.FGLocalRun` |
| G1.4 | CLAIMS G1.4 | finalized safety over FG traces | FGStore (part 2) | `Consensus.Goldilocks.Store.Growing.FinalizedSafety` |
| G1.10 | CLAIMS G1.10 (the core, with the own proposal) | quorum-free entries, for any quorum rule: the namers of `E` are not a quorum for a block of `X`'s chain with entry `E` (CLAIMS: weight below `q`, the stock rule), and the progress set after `X` is not a quorum | FGStore (part 2) | `Consensus.Goldilocks.Store.namers`, `Consensus.Goldilocks.Store.QuorumFreeEntries` |
| — | the part-2 bundle, under growing faults | the above, at one and at every parameter set | FGStore (part 2) | `Consensus.Goldilocks.Store.Growing.FGStoreTraceAt`, `Consensus.Goldilocks.Store.Growing.FGStoreTrace` |
| — | CLAIMS §"L1: components / Finality gadget" (notation: entry, window, `D`) | an entry block; an honest proposal (P5's inclusion rule, **weaker than CLAIMS**: only the pooled attestations for the parent's current entry, target or timeout, not every one valid against the parent's state; docs/decisions.md "Final liveness"); the good window `GW(E, a, k_F)` (P1–P6; P7 is `FGLocalRun`; P2's signers are a quorum for the parent's chain under the run's rule, in CLAIMS their weight is at least `q`); a block that justifies an entry without leaving its height first | FGStore (part 3) | `Consensus.Goldilocks.Store.IsEntry`, `Consensus.Goldilocks.Store.HonestProposal`, `Consensus.Goldilocks.Store.GoodWindow`, `Consensus.Goldilocks.Store.JustifiesEntry` |
| G1.6 | CLAIMS G1.6 (theorem A) | entry whose previous height is justified | FGStore (part 3) | `Consensus.Goldilocks.Store.Growing.PreviousHeightJustifiedEntry` |
| G1.7 | CLAIMS G1.7 (theorem B) | entry whose previous height is not justified, two windows | FGStore (part 3) | `Consensus.Goldilocks.Store.Growing.PreviousHeightNotJustifiedEntry` |
| G1.8 | CLAIMS G1.8 (corollary C) | (a) crossing bound; (b) coverage after failed entries, by slot `T.slot + D₀ + D₁` (stronger than CLAIMS: `T₁` is any ancestor of `T`, not an entry strictly below it, and without the premise that the entries after `T₁` cross by timeout; the proof uses neither) | FGStore (part 3) | `Consensus.Goldilocks.Store.Growing.Crossing`, `Consensus.Goldilocks.Store.Growing.Coverage` |
| G1.9 (a) | CLAIMS G1.9 (a) | cache acceptance per `update_finality` call | FGStore (part 3) | `Consensus.Goldilocks.Store.afterJustification`, `Consensus.Goldilocks.Store.CacheAcceptance` |
| — | the part-3 bundle, under growing faults: G1.6–G1.8 (G1.9 (a) remains a separate per-call lemma, `Store.cache_acceptance`) | G1.6–G1.8, at one and at every parameter set | FGStore (part 3) | `Consensus.Goldilocks.Store.Growing.FGStoreServiceAt`, `Consensus.Goldilocks.Store.Growing.FGStoreService` |

Modelling notes: `Σ.T` and `Σ.σ` are kept by root (the store's duplicate test is by root, so a held root names one
block); genesis takes an AC payload `acp₀` (never read). Restart keeps `Σ`, so it is no store step. Not yet
stated: G0.3's "a block that leaves `Φ.tree` never returns" (proved is only that, across one call, a block of the tree that
extends the new `Φ.F` stays in the tree, `Consensus.Goldilocks.AC.callOK_retains`);
G0.1 (store)'s "does not depend on the node, the arrival order or the time" (it follows from `ChainStateOfChain`
under NoColl in F.3's form, and is stated with part 2, where two stores meet); G1.9 (b) (stated under growing faults as `Healing.Growing.CacheAcceptance`, Healing, at every acceptance by a node honest at its cut); G1.10's C1.1 scope (a)–(c) (Compose), and `Sync` over FG traces (with the statements that need it).
Witnesses in `ConsensusLeanTest/Goldilocks/FGStore/`, on one-validator traces: `Service.lean` and `Entry.lean` (G1.6, G1.7,
G1.9 (a)), `QuorumFree.lean` (G1.10) and `CrossingRejection.lean` (G1.8 (a)); for G1.4, two runs with a faulty validator in
`ConsensusLeanTest/Goldilocks/FG/`, `Faulty.lean` and `FaultyFinalization.lean`. Proved, no example: all of part 1
(`FGStoreLocal`) and G1.8 (b).

## ACBase

SPEC: §"Available chain: Goldilocks". Milestone `ACBase` covers the AC module's L0 nodes:
the AC interface over frames, reachable AC states, the AC trace contract with `Sync_AC` and `Carry`, the
Goldilocks AC, and F.1, A0.1–A0.9. The step lemmas A1.1–A1.9 are in §"AC steps".

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | `Spec/Trace` | the component trace carrier: cuts, events, positions, labels, structural stuttering, awake | — | `Consensus.Goldilocks.Trace`, `Consensus.Goldilocks.Trace.state`, `Consensus.Goldilocks.Trace.CallAt` |
| — | SPEC `shared/composition.tex` §"The available chain" | the AC interface (nine functions, executable), duty heads, emissions with their read point, calls | — | `Consensus.Goldilocks.ACInterface`, `Consensus.Goldilocks.DutyHead`, `Consensus.Goldilocks.Emission`, `Consensus.Goldilocks.ACInterface.Call`, `Consensus.Goldilocks.ACInterface.step` |
| C0.5 (a), (b); CLAIMS §"How to read the DAG" | reachability: the frame law, the input contract, one coherent set | initial frame, call law, reachable states | — | `Consensus.Goldilocks.ACInterface.InitialFrame`, `Consensus.Goldilocks.ACInterface.FrameIn`, `Consensus.Goldilocks.ACInterface.CallOK`, `Consensus.Goldilocks.ACInterface.CallStep`, `Consensus.Goldilocks.ACInterface.ReachableAt` |
| A0.6, A0.9 | SPEC `shared/composition.tex` requirements 1–3 and 5 | the interface requirements over reachable states | — | `Consensus.Goldilocks.ACInterface.HeadOK`, `Consensus.Goldilocks.ACInterface.AtReachable`, `Consensus.Goldilocks.ACInterface.ReqHeads`, `Consensus.Goldilocks.ACInterface.ReqSource`, `Consensus.Goldilocks.ACInterface.ReqOutputs`, `Consensus.Goldilocks.ACInterface.ReqPayload`, `Consensus.Goldilocks.ACInterface.Requirements` |
| C0.5 (a), (b); CLAIMS §Runs | the AC trace | labels (call, frame, emissions), the trace contract | — | `Consensus.Goldilocks.ACLabel`, `Consensus.Goldilocks.ACTrace`, `Consensus.Goldilocks.ACLocalRun` |
| — | CLAIMS §Premises `Sync[a,b]` (with acceptance relay) | `Sync` over an AC trace, wake-adjusted deadlines | — | `Consensus.Goldilocks.SyncAC`, `Consensus.Goldilocks.ACTrace.deadline`, `Consensus.Goldilocks.ACTrace.lastWake` |
| — | SPEC §"Schedule", §"State" | AC parameters (the lock window `k ≥ 2`, the fast-lock increment `c ≥ 2`, no `c ≤ k`), `t_s = 4Δs`, votes, payload, locks (block, slot, fast bit and the expiry fixed at the write), state, initial state, joined | — | `Consensus.Goldilocks.AC.ACParams`, `Consensus.Goldilocks.AC.ACParams.c`, `Consensus.Goldilocks.AC.ACParams.ts`, `Consensus.Goldilocks.AC.Vote`, `Consensus.Goldilocks.AC.Payload`, `Consensus.Goldilocks.AC.Lock`, `Consensus.Goldilocks.AC.ETime`, `Consensus.Goldilocks.AC.ACState`, `Consensus.Goldilocks.AC.ACState.initial`, `Consensus.Goldilocks.AC.joined` |
| — | SPEC §"Votes and views" | blocks by root, deepest (ties by root order), payload check, admission, resolution, views, merged view, counting, voter block tree, vote domain (SPEC's full-tree fallback, `docs/decisions.md` §"Goldilocks model choices": the voter block tree, or the whole tree when it has no viable block) | — | `Consensus.Goldilocks.AC.InTree`, `Consensus.Goldilocks.AC.lookup`, `Consensus.Goldilocks.AC.deepest`, `Consensus.Goldilocks.AC.validPayload`, `Consensus.Goldilocks.AC.admitVote`, `Consensus.Goldilocks.AC.resolutionTime`, `Consensus.Goldilocks.AC.voteView`, `Consensus.Goldilocks.AC.latestView`, `Consensus.Goldilocks.AC.mergedVoteView`, `Consensus.Goldilocks.AC.equivocators`, `Consensus.Goldilocks.AC.supporters`, `Consensus.Goldilocks.AC.voterBlockTree`, `Consensus.Goldilocks.AC.voteDomain` |
| — | SPEC §"Locks" | live locks (a lock is live at `t` while `slot(t) ≤ l.expiry`; every write sets an expiry between its slot `+ 2` and its slot `+ k`, so no written lock lives longer than `k` slots); the fast-lock expiry (`fastExpiry`: the latest expiry `E` of the live fast locks of earlier slots `l.slot < s` plus `c`, at least `s + 2`, at most `s + k`; `min(s + k, s + c)` when no live fast lock of an earlier slot remains; `E` is the node's local fast-lock history, not branch support: a lock moved back or unlocked to `Φ.F`, or on genesis or a common prefix, still counts); anchor, veto, add_locks, opponents, unlock (moving a lock back keeps its slot, fast bit and expiry) | — | `Consensus.Goldilocks.AC.Lock.LiveAt`, `Consensus.Goldilocks.AC.fastExpiry`, `Consensus.Goldilocks.AC.liveLocks`, `Consensus.Goldilocks.AC.getAnchor`, `Consensus.Goldilocks.AC.conflictsWithLock`, `Consensus.Goldilocks.AC.addLocks`, `Consensus.Goldilocks.AC.opponents`, `Consensus.Goldilocks.AC.unlock` |
| — | SPEC §"Fork choice", §"Confirmation" | score, eligibility, walk, head; the update (a veto stops only the record: over the blocks of the result's path that conflict with no live lock, a fast lock with `fastExpiry` on the deepest one that passes the fast test and, independently, a slow lock of expiry `s + k` on the deepest one that the `k − 1` previous saved results extend, each written when it exists), the optimistic confirmation (a fast lock with `fastExpiry`), the confirmed tip | — | `Consensus.Goldilocks.AC.headScore`, `Consensus.Goldilocks.AC.ghost`, `Consensus.Goldilocks.AC.getHead`, `Consensus.Goldilocks.AC.acHead`, `Consensus.Goldilocks.AC.updateConfirmation`, `Consensus.Goldilocks.AC.optimisticConfirmation`, `Consensus.Goldilocks.AC.acConfirmed` |
| — | SPEC §"Node actions", §"Joining and restart" | the vote (its head walks the vote domain, with SPEC's full-tree fallback, `docs/decisions.md` §"Goldilocks model choices"), the handlers, the proposal, the FG update, the restart; the Goldilocks AC | — | `Consensus.Goldilocks.AC.tryVote`, `Consensus.Goldilocks.AC.acOnMessage`, `Consensus.Goldilocks.AC.acOnBlock`, `Consensus.Goldilocks.AC.acOnTick`, `Consensus.Goldilocks.AC.acProposal`, `Consensus.Goldilocks.AC.acToFG`, `Consensus.Goldilocks.AC.acRestart`, `Consensus.Goldilocks.AC.goldilocksAC` |
| — | SPEC §"Schedule" (committees of one common size); `docs/decisions.md` §"Committee modelling" | the public committee size, the denominator of the fast, optimistic and unlock thresholds (`n` at the population binding); the own vote permission of each slot, installed at `init` and kept by the restart (`true` everywhere at the population binding; `tryVote` admits, emits and optimistically checks its own vote only when it holds, and records `votedSlot` either way) | — | `Consensus.Goldilocks.AC.ACParams.committeeSize`, `Consensus.Goldilocks.AC.ACState.mayVote` |
| — | CLAIMS `Carry` (before A1.1), `h_t` (§Runs), §Premises fault bound | over AC traces | — | `Consensus.Goldilocks.AC.GTrace`, `Consensus.Goldilocks.AC.CarryAt`, `Consensus.Goldilocks.AC.JoinedAt`, `Consensus.Goldilocks.AC.FaultBound` |
| F.1 | CLAIMS F.1 (a), (b), (c) | slot arithmetic; lock expiry (the live locks are constant within a slot, since a lock is live while `slot(t) ≤ l.expiry`); joining | `ACBase` | `Consensus.Goldilocks.AC.SlotArithmetic`, `Consensus.Goldilocks.AC.LockExpiry`, `Consensus.Goldilocks.AC.JoinedFrom`, `Consensus.Goldilocks.AC.JoinedAwake` |
| A0.1 | CLAIMS A0.1 | pool capacity, admission slots, stamps, a block adds no vote but the node's own (its declared head votes are never admitted), stamps along parent edges. The block clause identifies no emitted head. **Stronger than CLAIMS**: admission slots holds for every call from every state and frame, and the block statement for every `ac_on_block` from every state and frame; CLAIMS states both for lawful calls from reachable states | `ACBase` | `Consensus.Goldilocks.AC.PoolCap`, `Consensus.Goldilocks.AC.AdmissionSlots`, `Consensus.Goldilocks.AC.StampStable`, `Consensus.Goldilocks.AC.BlockAddsOnlyOwnVote`, `Consensus.Goldilocks.AC.StampParent` |
| A0.2 | CLAIMS A0.2 | resolution is stable; support heads in the tree, opponents of `Φ.F` | `ACBase` | `Consensus.Goldilocks.AC.ResolutionStable`, `Consensus.Goldilocks.AC.SupportInTree` |
| A0.3 | CLAIMS A0.3 | supporters, opponents, majority chain, optimistic chain, merged-view opponents (reading: the claim's "slot-`(s+1)` voter" is a reachable state whose last call is in slot `σ + 1`; a declared head vote counts in the merged view only when the pool holds it or two distinct votes of its validator, so the statement has no acceptance-time premise) | `ACBase` | `Consensus.Goldilocks.AC.SupportersAntitone`, `Consensus.Goldilocks.AC.OpponentsMonotone`, `Consensus.Goldilocks.AC.MajorityChain`, `Consensus.Goldilocks.AC.OptimisticChain`, `Consensus.Goldilocks.AC.MergedOpponents` |
| A0.4 | CLAIMS A0.4 (a)–(f) | live locks on one chain and viable; locks move back; unlock idempotent; no fallback; FG candidates. **Stronger than CLAIMS**: (a), (b) and (f) hold at a reachable state at every time `t`, also before the state's last call `t₀` (CLAIMS' "at every time" reads the node's state at `t`, so `t₀ ≤ t`) | `ACBase` | `Consensus.Goldilocks.AC.LiveLocksChain`, `Consensus.Goldilocks.AC.MovesBack`, `Consensus.Goldilocks.AC.LocksMoveBack`, `Consensus.Goldilocks.AC.UnlockIdempotent`, `Consensus.Goldilocks.AC.UnlockNoFallback`, `Consensus.Goldilocks.AC.CandidatesChain` |
| A0.5 | CLAIMS A0.5 | lock to tip. **Stronger than CLAIMS**: at a reachable state at every time `t`, also before the state's last call `t₀` | `ACBase` | `Consensus.Goldilocks.AC.LockToTip` |
| A0.6 | CLAIMS A0.6 | requirements 1–3 for the AC | `ACBase` | `Consensus.Goldilocks.AC.InterfaceRequirements` |
| A0.7 | CLAIMS A0.7 | the restart state (locks and `latest_confirmed` kept; pools empty; the statement leaves out that `mayVote` is kept too); a joined node erased no recent vote | `ACBase` | `Consensus.Goldilocks.AC.RestartState`, `Consensus.Goldilocks.AC.JoinedKeepsVotes` |
| A0.8 | CLAIMS A0.8 | one vote per slot, across restarts | `ACBase` | `Consensus.Goldilocks.AC.OneVotePerSlot` |
| A0.9 | CLAIMS A0.9 | requirement 5 for the AC | `ACBase` | `Consensus.Goldilocks.AC.ProposalPayloadValid` |
| — | not a claims node | the AC trace contract gives reachable states | `ACBase` | `Consensus.Goldilocks.LocalRunReachable` |
| — | the milestone | all of the above, at one and at every AC parameter set | `ACBase` | `Consensus.Goldilocks.AC.ACBaseAt`, `Consensus.Goldilocks.AC.ACBase` |

Modelling choices:

- **Signatures** are not modelled, as for the FG's attestations. The signer of a vote is its `val`,
  unforgeability is a run premise, and the payload check keeps only the slot clause and the support clause (A0.9's
  "valid seat signature" has no Lean counterpart). Committees enter the AC only as the public size
  `committeeSize` of its thresholds and the own permission `mayVote`; at the population binding every committee
  is `V`.
- **Blocks by name.** The AC holds roots. "`H ∈ Φ.tree`" means the tree holds a block with that root.
- **Time.** Stamps live on `WithBot (WithTop Time)`, with `timestamp[genesis] = −∞`. A vote or block the AC never
  accepted reads `+∞`, which no rule reads at a reachable state.
- **"Deepest, ties by root order"** is defined in `AC` over the depth inside the frame tree, and the smaller root
  wins a tie; the same rule breaks the walk's score ties.
- **The walk** is bounded by the size of the frame tree (`FrameOK.finite`).
- **The restart** stamps every non-genesis root in the frame with its restart time, keeps genesis
  at `⊥` and roots outside the frame at `⊤`, and emits nothing. No replay order is a parameter.
  A restart keeps the locks, `latest_confirmed` and the vote permission `mayVote`; the pools are empty after it.
- **The own vote's re-entrant `try_vote`** is not unfolded: it returns at once because `voted_slot = s` is written
  first.
- **Placement.** The generic interface cannot name votes or joining, so `Carry`, `h_t` and the fault bound are in
  `Spec/AC/Premises`, not `Spec/AC/Trace`.
- **`Sync` over the AC trace**:
  - An honest node forwards an AC message when its AC admits it. A block's declared head votes are not admitted
    and not forwarded. A refused receipt is not forwarded.
  - So the message clause triggers on every honest send or admission in `[a, b]` (`ACInterface.holdsMsg`; for the
    AC, the vote is in its pool after the call and was not before). The restart's replay is excluded, because it
    re-processes blocks already accepted, admits no vote and sends nothing (A0.7).
  - The message must be processed at a time in `[τ, deadline)`. A processing before `τ` does not count.
- **Reachability.** It starts at time `0`, with genesis as the slot-0 block with no parent and the AC's genesis
  payload (`InitialFrame`; for the AC, two empty lists).
- **Unforgeability.** The AC trace contract does not carry it; `ACRun` adds it as a premise over AC traces
  (`HonestObjects`, §"AC steps").
- **Proposal requirements** (`ReqHeads`' first clause, `ReqPayload`) are stated at slot starts,
  where the node calls `ac_proposal`. The other requirements hold at every later time.

Witnesses in `ConsensusLeanTest/Goldilocks/AC/Base.lean`, all of kind (a): `initial_reachable`, `proposal_at_slot_one` and
`localRun_one_tick`. The same file writes A1.3 per vote (a test of the AC trace contract,
not a milestone statement) as `CaseOneA13`, with the claim's premises over `ACLocalRun` (no `HonestObjects`). It is a
definition only: nothing in the repository proves it.

## AC steps

The claims A1.1–A1.9 are about one step of the AC over its traces: one vote, one update or one `ac_to_fg` call. They are
not proved in the repository as stated there, except a part of A1.5. This section has the vocabulary of these claims
that is in Lean.

What they are for is proved in the layered model. While the slots stay good (messages on time, and voters who outnumber
the others), every later vote extends what a node confirmed, every awake node confirms it later, and any two confirmed
blocks are on one chain: `Consensus.Layers.Chain.Outcome.Safe`, and `Consensus.Layers.Chain.Quick.Safe` for an optimistic
confirmation, if also fewer than half of every committee are faulty. `Consensus.Layers.Slots.TodayRun.engineClaims` proves both
for runs of the protocol. Of A1.5,
`Consensus.Goldilocks.AC.toFG_source` proves that a block returned by `ac_to_fg` is under a live fast lock of slot `slot(t) − 2`
or later, or is a deep candidate; that such a lock was written after `τ` is not stated in Lean. CLAIMS §"Lean status" has the details.

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC §"Confirmation" (named parts of the update and the optimistic check) | the update's path, fast test, fast selection (the raw test, unfiltered; the update's fast lock is the deepest fast block of the unvetoed part of the path) and counted votes; the optimistic selection; the block receipt | — | `Consensus.Goldilocks.AC.confirmationPath`, `Consensus.Goldilocks.AC.FastTest`, `Consensus.Goldilocks.AC.fastSelect`, `Consensus.Goldilocks.AC.fastCounted`, `Consensus.Goldilocks.AC.optimisticSelect`, `Consensus.Goldilocks.AC.blockReceipt` |
| — | CLAIMS §"L1 / Available chain" (events of the step lemmas) | votes and their viability; updates, results, fast lock writes of either origin with counted votes; `ac_to_fg` returns; proposals | — | `Consensus.Goldilocks.AC.VoteExtends`, `Consensus.Goldilocks.AC.CastAt`, `Consensus.Goldilocks.AC.UpdateAt`, `Consensus.Goldilocks.AC.ResultAt`, `Consensus.Goldilocks.AC.OptimisticPoint`, `Consensus.Goldilocks.AC.OptimisticLockAt`, `Consensus.Goldilocks.AC.ToFGAt`, `Consensus.Goldilocks.AC.ProposalAt` |
| — | CLAIMS §Runs (unforgeable signatures); FG acceptance (slot proposer) | honest objects over an AC trace (pool and received votes of honest validators were emitted; no fact about a block's declared head votes, which are not signed); the bundle with the trace contract | — | `Consensus.Goldilocks.AC.HonestObjects`, `Consensus.Goldilocks.AC.ACRun` |
| — | not a claims node (slot committees; `docs/decisions.md` §"Committee modelling") | a slot dictionary and its full form; over an AC trace, P under growing faults (honest pools and optimistic-check states hold only signatures of the slot's committee) and CS (fewer faulty members of the slot's committee than honest, awake and joined ones). That the counted votes of a merged view are by members too, declared head votes included, follows from P on a run | — | `Consensus.Goldilocks.AC.CommitteeDict`, `Consensus.Goldilocks.AC.FaultBoundK`, `Consensus.Goldilocks.AC.CommitteePAt` |

Modelling choices:

- **Unforgeability and FG acceptance** are premises over the AC trace (`HonestObjects`). Honest votes held by an honest node, in its pools or carried by its frame's blocks, were emitted earlier
  by their validator's node. Every frame block has its slot's proposer. An honest proposer has at most one block per
  slot. `Spec/Run` discharges them through the projection.
- **Committees.** A slot dictionary `K` gives the committee of each slot. Its members cast the votes that the honest
  nodes hold (`CommitteePAt`), and the fault bound is charged to the slot committees (`FaultBoundK`). At the full
  dictionary with `committeeSize = n` these are the population facts (`FaultBound`).
- **Events inside a call** are named through the AC's own functions:
  - the update's fast selection, with the votes it counts, at the tick of `t_s + 6Δ`;
  - the optimistic check at its receipt states and after each own vote's admission (`OptimisticPoint`).

Witness in `ConsensusLeanTest/Goldilocks/AC/Base.lean`, kind (a): `acRun_one_tick` (the hypothesis `ACRun` is
satisfiable).

## Compose/AnyAC

SPEC: `shared/composition.tex` (§"State", §"Node", Figure "Node: handlers and duties"). Milestone `Compose/AnyAC`
covers the node parametric in the AC (`Spec/Node`) and the composition nodes C0.1–C0.5 stated at one node for **any**
AC meeting requirements 1–3 and 5 (`ACInterface.Requirements`); no AC, no run, no engine. The AC-only interface
consequences are stronger than that bundled premise: tips need only requirement 3 (`ReqOutputs`), proposal
parents and duty heads only requirement 1 (`ReqHeads`), and sources only requirement 2 (`ReqSource`).
The run-level composition (C1.1, Service, Healing, Regimes) is over `Spec/Run`, later.

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC `shared/composition.tex` §State | the node state `(Σ, 𝒜, Λ)` for an AC whose blocks carry attestation lists; its initial state; the frame `fg_to_ac(Σ)` | — | `Consensus.Goldilocks.NodeAC`, `Consensus.Goldilocks.NodeState`, `Consensus.Goldilocks.Node.init`, `Consensus.Goldilocks.Node.frame` |
| — | CLAIMS C0.5 | the cuts: an FG call with its observations (`FGLabel`, in `Spec/FG/Store/Label` so that FG traces share it), an AC call with its `ACLabel`; the AC calls with the frame recomputed | — | `Consensus.Goldilocks.FGLabel`, `Consensus.Goldilocks.Cut`, `Consensus.Goldilocks.Node.acCall`, `Consensus.Goldilocks.Node.acProposal`, `Consensus.Goldilocks.Node.acToFG` |
| — | SPEC `shared/composition.tex` Figure "Node: handlers and duties" | the handlers: `on_block`, `on_ac_message`, `on_attestation`, a restart, `propose_block` (the block it makes), `attest` | — | `Consensus.Goldilocks.Node.onBlock`, `Consensus.Goldilocks.Node.onMessage`, `Consensus.Goldilocks.Node.onAttestation`, `Consensus.Goldilocks.Node.restart`, `Consensus.Goldilocks.Node.mkBlock`, `Consensus.Goldilocks.Node.proposeBlock`, `Consensus.Goldilocks.Node.attest` |
| C0.4 | SPEC §Node (`on_tick`); CLAIMS C0.4 | the tick steps as data, their order, the proposer test, one step, the fold, `on_tick` | — | `Consensus.Goldilocks.Node.TickStep`, `Consensus.Goldilocks.Node.tickSteps`, `Consensus.Goldilocks.Node.Proposes`, `Consensus.Goldilocks.Node.tickStep`, `Consensus.Goldilocks.Node.runSteps`, `Consensus.Goldilocks.Node.onTick` |
| — | SPEC §Model, §Node, §Blocks (wire checks) | top-level events and their handler; the wire checks of a delivery | — | `Consensus.Goldilocks.Node.Event`, `Consensus.Goldilocks.Node.exec`, `Consensus.Goldilocks.Node.WireOK` |
| C0.4 | SPEC §Model, §Node (restart, tick, then the objects of a time) | the phase of a node in a time; configurations; when an event may run; one event; reachable configurations | — | `Consensus.Goldilocks.Node.Phase`, `Consensus.Goldilocks.Node.Phase.at`, `Consensus.Goldilocks.Node.Config`, `Consensus.Goldilocks.Node.Config.init`, `Consensus.Goldilocks.Node.EventOK`, `Consensus.Goldilocks.Node.Event.phaseAfter`, `Consensus.Goldilocks.Node.Step`, `Consensus.Goldilocks.Node.Reaches`, `Consensus.Goldilocks.Node.Reachable` |
| C0.5 | CLAIMS C0.5 | the law of one cut; a chain of cuts | — | `Consensus.Goldilocks.Node.CutStep`, `Consensus.Goldilocks.Node.CutChain` |
| A0.6, A0.9 | CLAIMS A0.6, A0.9 (consequences); C0.1 at the AC; C0.5 (c) | stronger than assuming requirements 1–3 and 5: tips are nested from `ReqOutputs` alone; the proposal parent and every duty head are held and extend `Φ.F` from `ReqHeads` alone; the source is held and extends `Φ.F` from `ReqSource` alone | Compose/AnyAC | `Consensus.Goldilocks.Compose.TipsNested`, `Consensus.Goldilocks.Compose.ProposalParentHeld`, `Consensus.Goldilocks.Compose.SourceHeld`, `Consensus.Goldilocks.Compose.DutyHeadsHeld`, `Consensus.Goldilocks.Compose.InterfaceStatements`, `Consensus.Goldilocks.Compose.ComposeInterfaceStatements` |
| C0.1 | CLAIMS C0.1 | three tips on one chain at the node: `TipsNested` (Compose/Interface) at the node's reachable AC states (`ACStatesReachable`) inside the accepted tree (`Store.AcceptedTree`); no separate statement | Compose/AnyAC | `Consensus.Goldilocks.Compose.TipsNested`, `Consensus.Goldilocks.Compose.ACStatesReachable` |
| C0.2 | CLAIMS C0.2 (both halves) | finalized monotone along reachable configurations, across restarts; a restart keeps `Σ` and `Λ` | Compose/AnyAC | `Consensus.Goldilocks.Compose.FinalizedMonotone`, `Consensus.Goldilocks.Compose.RestartKeepsFG` |
| C0.3 | CLAIMS C0.3 | honest blocks are accepted (with `NoColl` on the tree with the block) | Compose/AnyAC | `Consensus.Goldilocks.Compose.NoCollOn`, `Consensus.Goldilocks.Compose.HonestBlockAccepted` |
| C0.4 | CLAIMS C0.4 | the shape of a tick's cuts | Compose/AnyAC | `Consensus.Goldilocks.Compose.ProposalCuts`, `Consensus.Goldilocks.Compose.UpdateCuts`, `Consensus.Goldilocks.Compose.TickShape`, `Consensus.Goldilocks.Compose.TickOrder` |
| C0.5 (b) | CLAIMS C0.5 (b) | the AC sees only blocks the FG accepted: an `ac_on_block(B)` cut comes right after the FG cut accepting `B`, `B` is not of a future slot, its root is new, its full parent is held, it extends `Σ.F` and `state_transition` passes from the parent's state | Compose/AnyAC | `Consensus.Goldilocks.Compose.ACSeesAcceptedBlocks` |
| C0.5 | CLAIMS C0.5 (a), (b), (c) | every handler's cuts obey the cut law; the AC's states are reachable AC states inside the accepted tree; the FG's states are reachable; the record is a client run; the sources are held; attestations signed only in ticks | Compose/AnyAC | `Consensus.Goldilocks.Compose.ExecIsCutChain`, `Consensus.Goldilocks.Compose.ACStatesReachable`, `Consensus.Goldilocks.Compose.FGStatesReachable`, `Consensus.Goldilocks.Compose.RecordIsClientRun`, `Consensus.Goldilocks.Compose.SourcesHeld`, `Consensus.Goldilocks.Compose.SignedOnlyInTicks` |
| — | the bundles | all of the above | Compose/AnyAC | `Consensus.Goldilocks.Compose.NodeStatements`, `Consensus.Goldilocks.Compose.ComposeNodeStatements` |

Modelling choices:

- **The node is parametric in the AC and the digest.** `NodeAC P := ACInterface P (List (FG.Att P.n))`; the
  digest `dg` and the validator `self` are arguments. `Spec/Node` does not import the AC; `Spec/Run` plugs in
  `goldilocksAC`. The clock is not a field of the node state: every handler takes the time,
  and `Node.Config` carries it with the phase.
- **Cuts are component calls.** Every handler returns its cuts in order; an AC cut carries the
  call, the frame `fg_to_ac(Σ)` recomputed before it, and the emissions (`ACLabel`, shared with `Spec/AC/Trace`);
  `ac_proposal` and `ac_to_fg` are cuts with no emissions and their returned value is used by the node. An FG cut
  carries its observations (`FGLabel`): the block and whether it was accepted, the attestation processed, the
  source and the attestation signed. A refused `fg_on_block` is a cut (a call with no write); a dropped future-slot
  block is no cut (no call). The broadcast of an own object is not a cut: a run observes it as the acceptance (own
  block) or the signing (own attestation).
- **The tick carries the input** (`Node.Event.tick x`): the engine's header input that `mkBlock` writes into the
  proposal's `Block.input` and that no handler reads. Statements over a tick quantify over it (`Step … (.tick x)`);
  `RunTrace.TickAt` hides it (`∃ x`).
- **`Node.Reachable` over-approximates a run.** `Node.Step` enforces composition.tex's order within a time (a
  restart in phase `pre`; the tick at a public time in phase `pre`, leaving `post`; a delivery at a public time
  only in `post`) and the wire checks. Three obligations are left to `Spec/Run`: (i) an awake node ticks at every
  public time; (ii) a restart follows a sleep (no cuts in between) and happens once per wake; (iii) an asleep node
  receives nothing. Signatures are not modelled at the node: unforgeability is a run condition.
- **C0.3** is stated on the intermediate states of the tick (`tickStep … .acTick`, then `acProposal`) and the
  block `mkBlock` makes, with the hypotheses an actual tick step (`Node.Step … .tick`), `Proposes`, genesis's root
  its digest, and `NoCollOn` on the tree with the block for the root-newness clause (and the acceptance, which
  needs it). Its well-formedness clause for the block's attestations (the assertion of `state_transition`)
  covers the node's own attestations, which need an FG client fact: `create_attestation` yields well-formed
  attestations at entry states with the chain invariants, proved as `Consensus.Goldilocks.Compose.createAtt_wellFormed`.
- **C0.4** is the shape of a tick's cuts (`TickShape`); the restart/tick/deliveries order is `Node.Step` itself
  (definitional, as the claims file says). "Signed only in ticks" is C0.5 (c). **C0.5 (a)** uses `ACInterface.ReachableAt`
  with `U := Σ.T` (which only grows, so one coherent set serves the whole history) and the frame of the last call
  equal to the current `fg_to_ac(Σ)` (every acceptance is followed at once by `ac_on_block`; attestations do not
  change the frame).
- **C0.5 (b), the AC sees only FG-accepted blocks** is stated on the cuts of every event
  (`ACSeesAcceptedBlocks`): the list shape `… ++ fg (block B true) :: ac ℓ :: …` and the `fg_on_block` conditions at
  the FG state before the accepting cut. "A parent of smaller slot" is not repeated: it is the assertion of
  `state_transition` (`FGParams.stateTransition`), which the statement says passes. "With its slot's proposer" is
  not part of the statement: it is not a node fact (no node check reads the proposer), but the run law
  `LocalRunWith.proposerCredential` for a delivered block and `Proposes` for the own block (`accept_facts`), by the
  selected-duty repair (`docs/decisions.md` §"Goldilocks model choices"). A restart passes
  no block (the replay is inside `ac_restart`), so the restart clause is vacuous at the node.

Witnesses in `ConsensusLeanTest/Goldilocks/Compose/Statements.lean`, on `rootAC` (a stateless AC that proposes `Φ.F`):
kind (a) `rootAC_requirements`, `init_reachable`, `tick_at_zero`, `proposer_tick`; kind (b)
`reachable_after_tick`.

## Persist

SPEC: `shared/composition.tex` (§"Model"). Milestone `Persist` covers the spec's own run model
(`Spec/Run`), the run-level composition facts every later milestone reads (F.4, F.5 (run), C0.5's projections), and
C1.1's premises. The run is `Trace (Fin n) (NodeState A) (Cut A)`: labelled cuts are the component calls of
the honest nodes, grouped by top-level event; faulty nodes have no cuts.

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | CLAIMS §Model, §Runs; SPEC §Model | the run trace; its vocabulary: calls, restarts, block calls and acceptances, own blocks, signings, attestation and message calls and processing, emissions, sends-or-admissions (AC messages, attestations), the blocks that occur, the honest blocks, the latest wake, the delivery deadline `max(τ, w_y) + Δ'`, "the state at `t`" (before the first cut at a time `≥ t`), an own proposal at its slot's start, the horizon, the outputs at a cut | — | `Consensus.Goldilocks.RunTrace`, `Consensus.Goldilocks.RunTrace.IsCall`, `Consensus.Goldilocks.RunTrace.RestartAt`, `Consensus.Goldilocks.RunTrace.BlockCallAt`, `Consensus.Goldilocks.RunTrace.AcceptAt`, `Consensus.Goldilocks.RunTrace.OwnBlockAt`, `Consensus.Goldilocks.RunTrace.SignAt`, `Consensus.Goldilocks.RunTrace.AttCallAt`, `Consensus.Goldilocks.RunTrace.ProcessAttAt`, `Consensus.Goldilocks.RunTrace.EmitAt`, `Consensus.Goldilocks.RunTrace.MsgCallAt`, `Consensus.Goldilocks.RunTrace.ProcessMsgAt`, `Consensus.Goldilocks.RunTrace.SendOrAdmitAt`, `Consensus.Goldilocks.RunTrace.SendOrAdmitAttAt`, `Consensus.Goldilocks.RunTrace.Occurs`, `Consensus.Goldilocks.RunTrace.HonestBlocks`, `Consensus.Goldilocks.RunTrace.lastWake`, `Consensus.Goldilocks.RunTrace.deadline`, `Consensus.Goldilocks.RunTrace.FirstCutFrom`, `Consensus.Goldilocks.RunTrace.ProposesAt`, `Consensus.Goldilocks.RunTrace.InHorizon`, `Consensus.Goldilocks.RunTrace.finalizedAt`, `Consensus.Goldilocks.RunTrace.confirmedAt`, `Consensus.Goldilocks.RunTrace.headAt` |
| C0.4, C0.5 | CLAIMS §Runs | a top-level event's cuts as a group of consecutive cuts with the handler's labels in order; membership; a tick group; the phase an event runs in | — | `Consensus.Goldilocks.RunTrace.GroupAt`, `Consensus.Goldilocks.RunTrace.InGroup`, `Consensus.Goldilocks.RunTrace.TickAt`, `Consensus.Goldilocks.Node.Event.phase` |
| — | CLAIMS §Runs (admissibility); SPEC §Model | **the run law**: initial state, every cut in a group obeying the cut law, wire checks, time order from `0`, finiteness per bounded interval, restart < tick < delivery at one time, an awake node ticks exactly once at every public time, called only while awake, first call after a sleep is a restart and a wake is a restart (sleep = no cuts, wake = restart cut), the awake clamp past the last cut, unforgeability (own blocks, attestations, AC messages via the signer map `sg`) | — | `Consensus.Goldilocks.Node.LocalRun` |
| Premises | CLAIMS §Premises (`Sync[a,b]`, `GST(g)`, `Sleepy`, `Healthy(g)`; `h_t` awake and joined) | joined at `t`; `h_t`; `f < h_t`; delivery within the deadline (messages, blocks, acceptances, attestations); `Sync` on a window with an effective send time, with acceptance relay; `Sync[a, b]`; `GST(g)`; `Sleepy`; `Healthy(g)` | — | `Consensus.Goldilocks.RunTrace.JoinedAt`, `Consensus.Goldilocks.RunTrace.honestAwakeJoined`, `Consensus.Goldilocks.RunTrace.FaultBound`, `Consensus.Goldilocks.RunTrace.MsgDeliveredBy`, `Consensus.Goldilocks.RunTrace.BlockDeliveredBy`, `Consensus.Goldilocks.RunTrace.BlockAcceptedBy`, `Consensus.Goldilocks.RunTrace.AttDeliveredBy`, `Consensus.Goldilocks.RunTrace.SyncOn`, `Consensus.Goldilocks.RunTrace.SyncRun`, `Consensus.Goldilocks.RunTrace.GSTRun`, `Consensus.Goldilocks.RunTrace.HealthyRun` |
| — | SPEC §Composition; CLAIMS §Runs (carried votes) | the Goldilocks node (the node with the AC at the FG payload); its traces; a Goldilocks run (`LocalRun` with the vote's validator as signer, and the genesis root the digest of its content, so that C1.1 reaches the FG trace through `FGProjection`; it has no carried-vote unforgeability: a block's declared head votes are not signed, so the record gives its users no fact about them) | — | `Consensus.Goldilocks.goldilocksNode`, `Consensus.Goldilocks.GoldilocksTrace`, `Consensus.Goldilocks.GoldilocksRun` |
| C0.5 | CLAIMS C0.5 | the AC and FG labels of a cut; the AC projection (an `ACTrace` over the `𝒜` parts); the FG projection (an `FGTrace` over the `(Σ, Λ)` parts) | — | `Consensus.Goldilocks.RunTrace.acLabel`, `Consensus.Goldilocks.RunTrace.fgLabel`, `Consensus.Goldilocks.RunTrace.projAC`, `Consensus.Goldilocks.RunTrace.projFG` |
| NoColl | CLAIMS §Premises (`NoColl`) | `NoCollOn` on the objects of the run: the blocks that occur in it and genesis (held from `Store.init`, not necessarily the object of a block call; the claims' `NoColl` is over all objects and C0.3 takes it) | Persist | `Consensus.Goldilocks.Compose.NoCollRun` |
| F.5 (run) | CLAIMS F.5 (run) | the order facts (by time; restart < tick < delivery at one time; positions inside a tick; a send before its receipts); every run has them | Persist | `Consensus.Goldilocks.Compose.RunOrder`, `Consensus.Goldilocks.Compose.EventOrder` |
| F.4 | CLAIMS F.4 (D4) | awake on `[max(0, t − c − 1), t]` with `c + 1 ≥ 8Δ` gives awake and joined at `t`, for `t ≥ 0` (the interval is empty for `t < 0`) | Persist | `Consensus.Goldilocks.Compose.ReadyImpliesJoined` |
| C0.5 | CLAIMS C0.5 (last sentence) | the AC projection is an `ACLocalRun` (with `U` the honest blocks; for an AC with requirement 5 from each honest start, since the own block's `ac_on_block` needs `ac_valid_payload`); the FG projection is an `FGLocalRun` at `A.genesisPayload` (with the requirements and the genesis root, the premises of C0.3: the own block is accepted in its tick, so `own_first` holds); the Goldilocks run's AC projection is an `AC.ACRun`; the states at the start of every event are `Node.Reachable`; `Sync` projects to `SyncAC`; joining and `h_t` project | Persist | `Consensus.Goldilocks.Compose.ACProjection`, `Consensus.Goldilocks.Compose.FGProjection`, `Consensus.Goldilocks.Compose.GoldilocksACProjection`, `Consensus.Goldilocks.Compose.GroupStatesReachable`, `Consensus.Goldilocks.Compose.SyncProjection`, `Consensus.Goldilocks.Compose.JoinedProjection` |

Modelling choices:

- **Cuts are component calls, grouped by top-level event.** The run records a tick, a delivery or a restart of an
  honest node as consecutive cuts with one `event` id, positions `0, 1, …`, and exactly the handler's cuts
  (`GroupAt`); a dropped future-slot block makes no cuts, so it is not an event. C0.4's order inside a tick is the
  position; the FG store's part 2 (`FGLocalRun`) encodes the same order through FG calls, independent of `pos`.
- **The three `Node.Reachable` obligations are closed by `LocalRun`**: (i) `ticks_at_public` (an awake honest node
  ticks exactly once at every public time); (ii) `restart_after_sleep`/`wake_is_restart` (the first call after a
  gap in `awake` is a restart, and a restart is a wake: once per wake); (iii) `called_only_awake` (an asleep node
  has no cuts, so it receives nothing). **The awake clamp**: no honest node is awake after the run's last cut
  (`InHorizon`), the obligation recorded for `ACLocalRun.restart_at_wake`. A consequence: `Healthy(g)`
  (awake on `[max(g, 0), ∞)`) forces an infinite run, and so does `Sleepy` (`f < h_t` at every slot's times needs
  `h_t > 0` forever); finite prefixes satisfy `Sync[a, b]` and `GST(g)` but neither regime. This is the intended
  reading (runs are `Nat`-indexed traces of the protocol running for ever, a tick at every public time); the kind
  (a) witness `periodicRun_localRun` with `periodicRun_healthy` (`ConsensusLeanTest/Goldilocks/Run/Statements.lean`, an infinite
  periodic `Node.LocalRun` on which `Healthy(0)` holds) shows this for `Healthy(0)`; `Sleepy` has no example.
- **`GST(g)`'s "as if sent at `g`"** is read for the deadline only: an object sent at `τ < g` has deadline
  `max(g, w_y) + Δ'`, and its delivery lower bound stays `τ` (it may be delivered before `g`).
- **Admissibility** (claims §"Runs"): unforgeability is a run law, not a node fact. The AC interface has no signer,
  so the signer of an AC message is a run parameter `sg`; `GoldilocksRun` fixes it as the vote's validator. A
  block's declared head votes are not signed objects, so no run law covers them. Likewise `Compose.Growing.CommitteeFacts`
  does not assume that the blocks of a frame declare only committee members: a valid block may declare
  a non-member, and that the counted votes are by members follows from P (§"AC steps"). The slot-key law
  on delivered blocks is the run law `LocalRunWith.proposerCredential`: a block delivered to an honest node names its
  slot's proposer, faulty proposers included (composition.tex §"Blocks": `B.proposer`'s slot key signs `B`; the
  paper's `state_transition` proposer assertion is not in the model's `state_transition`, `docs/decisions.md`
  §"Goldilocks model choices"). `AC.HonestObjects.proposer` (frame blocks) follows from it through the projection.
- **`Δ_F` is a parameter** of `SyncOn`/`SyncRun`/…, not a field of `Params`; its positivity `0 < Δ_F` (`deltaF`) and the
  order `Δ ≤ Δ_F` (`delta_le`; the generic network does not require it) are fields of `SyncOn`, so
  every premise built on it has them. `Sync` carries the acceptance-relay clause
  (`relay`), the own proposal as a send (`block`: accepted or own), and admissions (`SendOrAdmitAt`, mirroring
  `ACTrace.SendOrAdmit`; a block's declared head votes are never admitted). `GST(g)` is `SyncOn` on every time with `eff τ = max τ g`: only the deadline
  moves to `max(τ, g)`; the lower bound of the delivery interval stays the real send time `τ` (attestations have
  no lower bound). Its acceptance relay
  covers only acceptances at `τ ≥ g` (`SyncOn`'s relay window `Wr`): `GST(g)` re-delivers old
  objects but does not make them accepted (a block refused for a missing parent is not delivered again), so pre-`g`
  acceptance catch-up is the regime premise `Catch(κ)`, as in the claims.
- **Integer time.** The run keeps `Time = Int` (the claims take continuous time): "processed at a time in
  `[τ, deadline)`" is over integer times, and F.4's bridge reads "awake at `u`" as awake throughout `(u − 1, u]`.
- **"The state of `y` at `t`"** is `y`'s state before the first cut of the run at a time `≥ t` (`FirstCutFrom`),
  which is also its state at the end of time `t − 1` when `y` has no cut at `t`.
- **`JoinedProjection`** relates the run's `JoinedAt` to the AC's `joined` on the state before a cut at `t`, except
  at a restart cut: a restart sets `restart_time` only in its post-state.
- **AC-side notions over the AC projection**: votes, `Carry`, fast locks, `ac_to_fg`, viability at a vote are
  `AC.*` over `tr.projAC`; the run premises stay the run's, with `JoinedProjection`/`SyncProjection` bridging them
  to the AC projection's. The FG attestation cut is `Store.namers` over `tr.projFG`.

Witnesses in `ConsensusLeanTest/Goldilocks/Run/Statements.lean`: on `rootAC`, kind (a) `oneTickRun_localRun` (the hypothesis
`Node.LocalRun` is satisfiable: one tick at time `0`, the two AC cuts `tickCuts_eq`); on `idleAC` (`rootAC` with
`ac_proposal = ⊥`), kind (a) `periodicRun_localRun`, `periodicRun_healthy` (an infinite
periodic `Node.LocalRun`, a tick at every time, on which `Healthy(0)` holds: the regime premise is
satisfiable together with the awake clamp). The regime witness is over an AC that never proposes, not over
`GoldilocksRun`; no test has a `Sleepy` or `Healthy` run of the AC itself.

## Service

CLAIMS §"Available chain, after C1.1". None of these nodes is stated in Lean; the certified proof goes through the layered
model instead.

## Healing

The certified healing guarantees are proved in the layered model, for runs with a finite horizon and growing faults, and not
through the nodes H.1–H.4, HR.1–HR.5 and HS.0–HS.5 of the claims. Those nodes are not proved in the repository, except that
HR.5's guarantee is the cache acceptance below (G1.9 (b)). This section has the definitions of the healing nodes that are in Lean. The AC healing
vocabulary over driven AC traces is in `Milestones/Statements/Healing/AC`.

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| Premises | CLAIMS §"Healing: top-level statements" (the two premises), §"Healing: phase service" (shared premises, constants) | `Catch(κ)` over a run; no honest restart after `t`; the constants `D` and `C` with `G = G_p`. `Prop⁺(G_p)` and the shared premises of the HS nodes are not stated in Lean | Healing | `Consensus.Goldilocks.Healing.CatchRun`, `Consensus.Goldilocks.Healing.NoRestartAfter`, `Consensus.Goldilocks.Healing.D_HS`, `Consensus.Goldilocks.Healing.C_HS` |
| — | CLAIMS §"Healing: top-level statements" (notation, driven AC traces, the two premises) | `ḡ`, `Θ` (`4(k + 1)Δ` with the optimistic confirmation on, `(4k − 2)Δ` off); an honest proposal of slot `p` (the block made from `ac_proposal`: parent the returned duty head); a **driven** AC trace (assigned proposer, slot order, held parent, no future slot, honest slot = honest proposal; tick and proposal order of C0.4, including Driven (b)'s "before any object received at `t_s`": `proposal_first`, every AC message or block call of the proposer at its `ac_proposal`'s time comes after it) | Healing | `Consensus.Goldilocks.AC.gbar`, `Consensus.Goldilocks.AC.Θ`, `Consensus.Goldilocks.AC.HonestProposal`, `Consensus.Goldilocks.AC.Driven` |
| — | CLAIMS H.2 (run) | an honest proposal over the AC projection | Healing | `Consensus.Goldilocks.Healing.HonestProposalRun` |
| H.4 | CLAIMS H.4 | `T_heal` | Healing | `Consensus.Goldilocks.Healing.T_heal` |
| G1.9 (b), growing | CLAIMS G1.9 (b), HR.5 | **cache acceptance under growing faults**: every acceptance by a node honest at its cut puts its `σ.F` under `Σ.F`, when `3 f ≤ n − 1` with the faults counted at the cut; from any starts, no reset, time or height bound (at a constant honest set it implies HR.5). Proof `Healing.Growing.cache_acceptance` (`Lemmas/Growing/Healing/CacheAcceptance`) | Healing | `Consensus.Goldilocks.Healing.Growing.CacheAcceptance` |

Modelling choices:

- **Times.** "At `t`" is the state before the first cut at a time `≥ t` (`FirstCutFrom`).
- **`CatchRun` reads "extends `y`'s `Σ.F`" as block order** inside `tr.HonestBlocks H`, which holds every block of an honest
  node's accepted tree, faulty proposals included, and not inside `y`'s own tree: `y` need not hold the block yet.
- **Witnesses** (`ConsensusLeanTest/Goldilocks/Healing/Statements`): kind (a) for `Catch` and `NoRestartAfter`
  with the run laws, and for `Healthy(0)` with `Catch` and `NoRestartAfter` on the
  infinite periodic `idleAC` run; arithmetic checks of `C_HS`, HR.3's bound and `T_heal`.
- **Whole-run statements**: `Healthy(g)` (`HealthyRun`, `Spec/Run/GenericPremises`) keeps every honest
  validator awake on `[max(g, 0), ∞)`, and a run's awake function lies in its horizon (`LocalRunWith.awake_in_horizon`),
  so a run satisfying `Healthy(g)` with an honest validator is infinite. The trace of a model run is clamped to
  `[0, horizon]` (`awakeAt`, `Lemmas/Simulation/TraceDefs`). So statements over whole runs, as CLAIMS has them
  for HR.1, HR.3, HR.4 and HS.1–HS.4, do not apply to these runs. The certified healthy regime is one of the network
  model and ends at the horizon.

## Regimes

CLAIMS §"L2: regime theorems (skeleton)". The statements are over the Goldilocks run (`GoldilocksRun`, and
`Compose.NoCollRun` where the collision escape is allowed); the simulation carries runs of the
execution model to them. R.7 and R.8, which assume no regime, are in `Milestones/Statements/Regimes/Growing`, with their
vocabulary in `Regimes/Always`. The vocabulary of R.1 and R.2 is in `Regimes/Sleepy`. R.1's safety for ready readers is
the certified `Consensus.SleepyRun.sleepySafe`, proved in the layered model
(`Consensus.Layers.Slots.TodayRun.engineSleepySafe`). R.3–R.5 correspond to the certified rows `healedSafe`,
`healthyLive` and `persists`. For R.6 (weak continuation) there is an uncertified side
property, `Consensus.Goldilocks.GoldilocksContinues` (`Milestones/Statements/Continuation`), the Goldilocks instance of the
generic `Consensus.Continues` (`ConsensusLean/Milestones/Continuation`).

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | CLAIMS R.7 (G1.5's binding), R.8 (`outputValid`) | the attestations on the chain of a block of a node's tree; a valid output (in the tree, chain linked to genesis, each non-genesis block with its digest as root, accepted by the node, with its slot's proposer and an earlier parent) | Regimes | `Consensus.Goldilocks.Regimes.ChainAtts`, `Consensus.Goldilocks.Regimes.ValidOutput` |
| R.8 | CLAIMS R.8 (uses C0.1, C0.2, F.2, F.3) | **`nested`**: finalized ⪯ confirmed ⪯ head at every honest cut; **`finalMonotone`**: the honest finalized tip moves only to descendants, across restarts; **`outputValid`**: the finalized and confirmed outputs are valid outputs of the node's tree | Regimes | `Consensus.Goldilocks.Regimes.Growing.OutputsNested`, `Consensus.Goldilocks.Regimes.Growing.FinalizedMonotone`, `Consensus.Goldilocks.Regimes.Growing.OutputsValid` (under growing faults, at every cut of a node honest at its time) |
| — | CLAIMS R.1, R.2 | a read point, a point between a node's events, and the first cut after a time; the catch-up `12Δ − 1` in the protocol's `Δ` (at the simulation's `Δp = Δe` it is `12Δe − 1`); ready at `t` (honest, awake on `[max(0, t − c − 1), t]`) | Regimes | `Consensus.Goldilocks.Regimes.CutAfter`, `Consensus.Goldilocks.Regimes.ReadPoint`, `Consensus.Goldilocks.Regimes.Boundary`, `Consensus.Goldilocks.Regimes.catchUp`, `Consensus.Goldilocks.Regimes.ReadyAt` |
| R.2, inclusion | CLAIMS R.2 | in a sleepy run, the block of a leader that is ready when its slot starts and honest one delay later is on the chain that every ready user reads from 6 delays after the start on | layers | `Consensus.Layers.Slots.TodayRun.sleepy_inclusion` |
| OI | CLAIMS OI | with the optimistic confirmation on, the block of a leader that is ready when its slot starts and honest one delay later is on the chain that every ready user reads from 2 delays after the start on, if three quarters of the committee vote and the user was awake from the start of the slot before | layers | `Consensus.Layers.Slots.TodayRun.early_inclusion` |
| R.7 | CLAIMS R.7 (uses G1.3–G1.5) | **`finalAccountable`**: conflicting honest finalized tips convict `≥ 2q − n` validators from the attestations on two chains the readers hold; **`nonFraming`**: an honest validator signs no slashable pair; **`finalizedSafe`**: with `f < 2q − n`, honest finalized tips never conflict | Regimes | `Consensus.Goldilocks.Regimes.Growing.FinalAccountable`, `Consensus.Goldilocks.Regimes.Growing.NonFraming`, `Consensus.Goldilocks.Regimes.Growing.FinalizedSafe` (under growing faults: each reader honest at its own cut, non-framing at the later of the two signings, the fault bound at the later read) |

Modelling choices:

- **Reads** (R.1, R.2): a read is the confirmed output at a read point `(j, t)` (`ReadPoint`: the state before cut `j` is the
  state at `t`), evaluated at `t`. This covers the reads before each cut (`t = time j`, `confirmedAt`) and the
  read after all events at `t` (`CutAfter`, the model's end-of-time cut). `Ready` is the model's: honest and awake on
  `[max(0, t − c − 1), t]` with `c = 12Δ − 1`. There is
  no node-level prefix form: the run up to `b` is itself a run (`Consensus.CutShort`), so the claims apply to it. The run
  has no transactions; the certified `Consensus.SleepyRun.sleepyLive` speaks of them, and the inclusion of blocks is
  `sleepy_inclusion` (above).
- **Reads between AC calls.** The confirmed output reads the AC state and
  the frame `fg_to_ac(Σ)`, and the frame reads only `Σ.T`, `Σ.F`, `Σ.J`, `h_max`, `h_j` and `σ`. Of the FG cuts,
  `fg_on_attestation` changes only the pool, `fg_attest` only the record and the pool, and a refused `fg_on_block`
  nothing; the only frame-changing FG cut, an accepted `fg_on_block`, is followed in the same event by its
  `ac_on_block` (`Node.onBlock`, `proposeBlock`). So **at a point between two events of a node** (`Boundary`; every
  `CutAfter` point is one) its AC state and frame are those after its last AC call, and the read differs from that
  call's read only through the time argument, whose thresholds are public times, at which an awake node ticks.
  **Inside an event**, after an accepted `fg_on_block` and
  before its `ac_on_block`, the frame already has the new block (and possibly a higher `F` or floor) while the AC
  has not processed it. The model never reads such a state (a model cut is a whole event).
- **Ancestry across nodes is not claimed**, not even with a lag. An honest proposer finalizes by accepting its own block
  inside its tick, and the other nodes receive that block up to `Δ` later, so another node's confirmed read can be behind.
  Compatibility across nodes follows from the safety rows and R.8's `OutputsNested` (C0.1): `F_x ⪯ C_x`, and compatible
  `C_x`, `C_y`, imply compatible `F_x`, `C_y`.
- **Network model vs the spec's premises** (`docs/decisions.md` §"Network and delivery"): the
  generic engine uses delivery-time relay. L0 holds a message strictly before the bound
  (`PSync` deadline `max a g + Δ − 1`), which is the spec's strict processing deadline (`<`), so the
  protocol delay is `Δ_p = Δ_e`. The spec treats admission as an instantaneous send. For attestations,
  `Consensus.Goldilocks.Obligations.Growing.signed_row_service_psync_at` proves that the honest nodes process them in time when the
  slow messages arrive within their bound. The full
  transports `PSync ⇒ GSTRun`, `SyncUntil ⇒ SyncBefore` and `PSync 0 ⇒ SyncRun` (each under `Δ ≤ Δ_F`) are not
  stated, and `GoldilocksCorrect` does not assume them.
  **Attestations** (`docs/decisions.md` §"Network and delivery"): `SyncOn.attestation` keeps "signs or
  admits" and the deadline at `Δ_F`, but has no lower bound (`AttDeliveredBy`: a processing before the signing
  or admission counts), and `SyncOn` carries `delta_le : Δ ≤ Δ_F` (claims §"Parameters"). CLAIMS' `Sync` row says the same of an
  earlier processing. An honest node forwards an admitted attestation as the same
  object, which L0 counts as held from an earlier receipt, and one admitted from a block in the block's relay
  wrapper, which is not an FG attestation object and is served within `Δ`; an attestation's processing is never refused and the
  pool keeps it, so an earlier processing is as good. Blocks and messages keep the lower bound (fresh
  `.forward`/`.voteForward` wrappers; an earlier block receipt can be refused). The generic L0 two-bound
  network stays unordered. `ConsensusLeanTest/Goldilocks/Run/AttestationPremise` gives the two traces that refute
  the old clause and checks the new one on them.
- **Conflict** is incompatibility inside the honest blocks of the run (`tr.HonestBlocks H`), as in C1.1. G1.4
  (`Consensus.Goldilocks.Store.Growing.FinalizedSafety`) reads it inside the FG trace's coherent set `U`, which holds every honest tree.
- **`finalAccountable`** reads "conflicting honest reads convict from their own views" (G1.5: "among the attestations
  included on the chains held by the two readers, taken together") as: some block of each reader's tree at the cut
  of its read, whose chains' attestations together hold a slashable pair for each convicted validator. The fraction
  is G1.3's `2q − n` (`≥ n/3`, G1.1); the contract's `α` is set by `goldilocksContract`.
- **`NoColl`**: R.8 and `nonFraming` are `HoldsAlways` rows (no collision escape), so they take no `NoColl` and read
  ancestry in the node's own tree; `finalAccountable` and `finalizedSafe` take it.
- **`nonFraming`** is stated on honest signings. The engine has no slashing protection: the target row follows from
  the obligation `Consensus.Shape.GuardIdleAlways` of a chain shape, which `Consensus.Goldilocks.Simulation.guardIdle`
  proves (`Consensus.Model.Run.GuardIdle` on every valid execution), through `sysOf_nonFraming`; the run row serves
  the simulation.
- **`outputValid`**: the model's `Linked`/`PosIncreasing`/`Provenant` read as the output's chain in the node's tree
  linked to genesis with each block's root its digest (`RootOk`, for `Linked`), slots increasing, and each block
  accepted by the node with the slot's proposer (seen in a proposal role, for `Provenant`).
- **No example of a healthy run of this node.** `Healthy(0)` has
  the periodic run above, whose available chain never proposes. The certified `GoldilocksRegimesOccur` does not fill this gap. Its runs
  meet the regimes of the network model, and the simulation makes each of them a `Growing.GoldilocksRun`
  (`simTraceAt_goldilocksRun`), but these traces end at the horizon, while `HealthyRun` needs awake
  nodes forever. R.7 and R.8 have no premise beyond the run laws (and `NoColl`, `f < 2q − n` where
  stated).

## AsChainShape, Simulation and Obligations

CLAIMS: the Refinement row of the module table ("G1.5; the
engine simulates the node (C0.4 kept)"); the Obligations rows follow CLAIMS §"The endpoint's numbers" and §"The certified rows". SPEC:
`shared/composition.tex` (§"Blocks", §"Model"). The milestone writes the Goldilocks node as a generic
`ChainShape` (`AsChainShape`) so that the engine (`Spec/Model/Run`) runs it and the generic L1 theorems apply, and
states that every valid engine run is simulated by a run of the spec's node (`Spec/Run`), with the evidence binding
G1.5. The messages, queues and steps of the node are in `Spec/Engine`, which the direct family (`Family.lean`) and
the chain shape share; their names keep the namespace `AsChainShape`. Goldilocks' `Params` needs `1 ≤ n`; the family keeps that dependence out of its types (`PubState`).

The simulation interface and canonical trace are proof-side vocabulary in non-exposed
`Lemmas/Simulation/Interface` and `TraceDefs`, not part of the trusted statement surface.
The proofs use them through characterising lemmas. The digest adapter `dgOf` and delivery relation
`DeliverSeq` live beside their proof-side users in those leaves, not in `AsChainShape`.
`AsChainShape` is parametric in a vote binding: the binding's kinds, selection and participation kind, the vote
role and committee size it fixes, the population binding `stock` and the committee constructor, the
per-candidate role and the installed permission, the setup's mandatory vote binding and the family `goldilocks`.
Its population binding is `goldilocks {S with vote := stock}`. The contract (`Statements/Correct`) sets the
outage look-back `η = 8k + 6` and the committee look-ahead `5`; the certified statements cover
every vote binding (`docs/decisions.md` §"Committee modelling", §"Trusted surface and Challenge
scope").

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC §Blocks (the wire format) | the output identifiers and schema (`confirmed` serves available and stable, `finalized` final); the `n`-independent wire forms of an attestation and a vote (the validator index as a number) with their encodings and decodings; a header's protocol data (attestations, votes, support votes) and its decoding; the signed bodies (a vote, an attestation) and the unsigned relay wrapper; the wire objects over the vote binding's kinds | — | `Consensus.Goldilocks.AsChainShape.Out`, `Consensus.Goldilocks.AsChainShape.schema`, `Consensus.Goldilocks.AsChainShape.WireAtt`, `Consensus.Goldilocks.AsChainShape.WireVote`, `Consensus.Goldilocks.AsChainShape.Info`, `Consensus.Goldilocks.AsChainShape.encodeAtt`, `Consensus.Goldilocks.AsChainShape.decodeAtt`, `Consensus.Goldilocks.AsChainShape.encodeVote`, `Consensus.Goldilocks.AsChainShape.decodeVote`, `Consensus.Goldilocks.AsChainShape.encodeInfo`, `Consensus.Goldilocks.AsChainShape.decodeInfo`, `Consensus.Goldilocks.AsChainShape.Body`, `Consensus.Goldilocks.AsChainShape.Wire` |
| — | SPEC §Blocks (signatures: the slot key signs a block, a validator its votes and attestations); CLAIMS G1.5 (`conflicts`) | the canonical objects: an attestation signed by its validator in the `.poll` role, a vote of slot `s` signed by its validator in the vote role `voteRole s` (the `.poll` role at the population binding), a block's header signed by its proposer in its slot's proposer role **carrying** the canonical objects of its payload (`payloadObjs`), so that the engine can release blocks that carry them and a reader's view contains the evidence; the slashing rule `conflicts` (E1/E2 on two canonical attestation objects); the decoders of canonical objects (a received object is processed only in canonical form, anything else dropped) and the node event a received object stands for | — | `Consensus.Goldilocks.AsChainShape.voteObj`, `Consensus.Goldilocks.AsChainShape.attObj`, `Consensus.Goldilocks.AsChainShape.payloadObjs`, `Consensus.Goldilocks.AsChainShape.blockObj`, `Consensus.Goldilocks.AsChainShape.conflicts`, `Consensus.Goldilocks.AsChainShape.decodeBlock`, `Consensus.Goldilocks.AsChainShape.decodeVoteObj`, `Consensus.Goldilocks.AsChainShape.decodeAttObj`, `Consensus.Goldilocks.AsChainShape.canonEvent`, `Consensus.Goldilocks.AsChainShape.delivered` |
| F.3 | SPEC §Blocks (the root is the digest of the content); CLAIMS §Premises (`NoColl`) | the digest from the engine's hash with the genesis root `g`: genesis (no parent) has root `g`, any other block's root is `taggedRoot g (hash header)`, which reserves `g` for genesis; the header's parent reference is `.root` for `g` and `.digest r` otherwise, so a `.digest` parent never names genesis and every processed block is `RootOk` by construction; the digest of a header among those the engine passed; a block's header; the block of a header with its digest | — | `Consensus.Goldilocks.AsChainShape.parentRef`, `Consensus.Goldilocks.AsChainShape.parentRoot`, `Consensus.Goldilocks.Simulation.dgOf`, `Consensus.Goldilocks.AsChainShape.rootOf`, `Consensus.Goldilocks.AsChainShape.headerOf`, `Consensus.Goldilocks.AsChainShape.blockOf` |
| C0.4 | CLAIMS C0.4 (the steps at a public time); SPEC §Model (the engine) | **the shape**: slots of `4Δ_p`, the proposer chosen by the run at each slot (`.sized 1`; `runProposer` names it), everyone in the poll role, no scheduled committee duty (a committee binding supplies only its historical vote kind, its selection and the participation kind), the step order `[poll, poll, pollPropose, propose, poll, poll]` (two polls release the bodies queued since the last tick, so a proposal carries only released objects; the poll proposal step is the node's tick `ac_on_tick` at the public times, a duty so that it runs only awake; the slot proposal is `ac_proposal` with the own `on_block` on release; the first trailing poll runs the FG update `ac_to_fg` then `attest`, the trailing polls drain the tick's vote and attestation); the shape's state (own key, node state `(Σ, 𝒜, Λ)`, the clock, the outbox, the relay queue, the FG update due); emissions as bodies; a handler's result applied; relay queueing; processing a received object and a delivery; recording an own released object; the node's tick; the slot proposal; the FG update; a poll step; the chain of headers to a block; the output chains (`finalized` is `Σ.F`, `confirmed` is `ac_confirmed`); a restart (`durable` is the identity, so everything is durable and the queued bodies are kept; the paper's durable set, CLAIMS §Objects "Durable" (D4: Λ, Σ, the locks and the latest confirmation), is `restore ∘ durable`, through `ac_restart`); the shape | — | `Consensus.Goldilocks.AsChainShape.skeleton`, `Consensus.Goldilocks.AsChainShape.State`, `Consensus.Goldilocks.AsChainShape.emitted`, `Consensus.Goldilocks.AsChainShape.apply`, `Consensus.Goldilocks.AsChainShape.relayIf`, `Consensus.Goldilocks.AsChainShape.processOne`, `Consensus.Goldilocks.AsChainShape.process`, `Consensus.Goldilocks.AsChainShape.recordOwn`, `Consensus.Goldilocks.AsChainShape.nodeTick`, `Consensus.Goldilocks.AsChainShape.propose`, `Consensus.Goldilocks.AsChainShape.fgUpdate`, `Consensus.Goldilocks.AsChainShape.poll`, `Consensus.Goldilocks.AsChainShape.chainTo`, `Consensus.Goldilocks.AsChainShape.outOf`, `Consensus.Goldilocks.AsChainShape.restore`, `Consensus.Goldilocks.AsChainShape.goldilocksShape` |
| — | SPEC §Schedule ("The parameters are these") | the setup (the parameters not fixed by `pub`: the genesis root, `δ_t`, `k ≥ 2`, the fast increment `c ≥ 2`, the optimistic switch, the deep-source depth, the vote binding, the signing calendar and the release schedule); the AC parameters at `pub` with `n ≥ 1` (the committee size from the vote binding); the family's state (a Goldilocks state at every proof of `1 ≤ n`); **the family** at the population binding, `goldilocks {S with vote := stock}` | — | `Consensus.Goldilocks.AsChainShape.Setup`, `Consensus.Goldilocks.AsChainShape.Setup.params`, `Consensus.Goldilocks.AC.ACParams.pub`, `Consensus.Goldilocks.AsChainShape.Blk`, `Consensus.Goldilocks.AsChainShape.PubState`, `Consensus.Goldilocks.AsChainShape.goldilocks` |
| — | SPEC §"Schedule" leaves the selection open; `docs/decisions.md` §"Committee modelling" | **the vote binding**: its signing kinds with their public selection, the participation kind, and nonempty selections; the vote role of a slot (`.poll` without a participation kind, `.duty s k` with kind `k`) and the committee size (`n`; `min m n` for `.sized m`; `\|keys\|` for `.fixed keys`); the population binding (no kind) and the committee constructor (the one vote kind, selected by a public selection); the per-candidate role (a canonical vote of slot `s` in `voteRole s`, every other body in its duty's role); the installed permission (`mayVote s = p (voteRole s)` from the own-role membership `p` at `init`, for a committee binding only); **the family at a vote binding** supplied by the setup; a slot dictionary bound to the run's selection of the vote role | — | `Consensus.Goldilocks.AsChainShape.VoteBinding`, `Consensus.Goldilocks.AsChainShape.VoteBinding.voteRole`, `Consensus.Goldilocks.AsChainShape.VoteBinding.committeeSize`, `Consensus.Goldilocks.AsChainShape.stock`, `Consensus.Goldilocks.AsChainShape.VoteKind`, `Consensus.Goldilocks.AsChainShape.committee`, `Consensus.Goldilocks.AsChainShape.VoteBinding.candidateRole`, `Consensus.Goldilocks.AsChainShape.VoteBinding.installVote`, `Consensus.Goldilocks.AC.CommitteeDict.BindsSel` |
| C0.4 | CLAIMS table "Claims nodes by module", Refinement row ("the engine simulates the node (C0.4 kept)") | the vocabulary of the simulation: the honest keys of a run; the node's digest in a run; the shape's state at an engine cut; the time of the node's last tick or restart; an object released at its emission time (`ReleasedFrom`, including delivery-time votes); an admitted object relayed in a wrapper at that exact admission time (`RelayedFrom`, even at the horizon, without a future-awake escape); the node cuts of a delivery (`DeliverSeq`: one group per canonical object, none for a dropped one or for a canonical one whose handler makes no cut, a future-slot block) | — | `Consensus.Goldilocks.Simulation.honestKeys`, `Consensus.Goldilocks.Simulation.digestOf`, `Consensus.Goldilocks.Simulation.stateAt`, `Consensus.Goldilocks.Simulation.lastClock`, `Consensus.Goldilocks.Simulation.ReleasedFrom`, `Consensus.Goldilocks.Simulation.RelayedFrom`, `Consensus.Goldilocks.Simulation.DeliverSeq` |
| C0.4 | CLAIMS table "Claims nodes by module", Refinement row; C0.4; F.5 (run) | **the engine simulates the node**: a growing-fault `GoldilocksRun` at the engine's digest for the keys honest at each time and a monotone cut map `ι` (from `0`) with: the node state inside the shape's state agrees at every engine cut at which the reader is honest; the clock is the last tick or restart; a tick at a public time is the node's tick with the engine's input (the encoded mempool), one group, a tick at a non-public time has no cut; a delivery is the groups of its canonical objects in order; a restart is a restart group; every labelled node cut is in an engine event's range; for a key honest at that time, awake agrees up to the spec's horizon clamp; for a node honest at the cut's time, own blocks are released at their proposal time, votes and attestations from their emission, and admitted blocks and attestations relayed; a vote such a node emits, or newly admits to its pool from a vote message or a block, is forwarded in a poll envelope that the engine event containing that cut sends and first releases (`vote_forwarded`); every valid run (`ExecutionValid`) has one, under growing faults from the engine's own starts (`SimulatesAt`) | Simulation | `Consensus.Goldilocks.Simulation.SimulatesAt`, `Consensus.Goldilocks.Simulation.simTraceAt_simulates` |
| — | CLAIMS §Outputs | the chain trace reads the shape's outputs of the node state at the shape's clock | Simulation | `Consensus.Goldilocks.Simulation.ReadIsOut` |
| NoColl | CLAIMS §Premises (`NoColl`); F.3 | with tagged roots, no other block has the genesis root; **`NoColl` transport**: a valid engine run with no observed hash collision gives `NoCollRun` over its canonical trace, not arbitrary simulation witnesses; the engine run and provenance suppliers it uses are proved (no `sorry` remains under `Lemmas/Simulation`) | Simulation | `Consensus.Goldilocks.Simulation.noCollRun_simTraceAt` |
| G1.5 | CLAIMS G1.5 (targets `nonFraming`, `finalAccountable`) | (a) `conflicts` holds exactly of the canonical objects of two `slashable` attestations; (b) every attestation carried by a block held by a node honest at its engine cut is in that node's view as its canonical object; (c) in a valid run whose canonical trace has `NoCollRun` (from no observed collision, `noCollRun_simTraceAt`), two finalized reads of nodes each honest at its own engine cut are compatible or at least `2q − n` validators are slashable on the two views together (the run-level G1.3; the evidence is the two whole views, as in the generic L0 `convicts`, so (c) is weaker than G1.5, which takes the attestations included on the two chains; a chain-restricted form would be a separate statement); `nonFraming` is the generic `System.NonFraming` of the compiled family (Lemmas `sysOf_nonFraming`) | Simulation | `Consensus.Goldilocks.Simulation.ConflictsIff`, `Consensus.Goldilocks.Simulation.held_att_in_view_at` |
| — | CLAIMS §"The endpoint's numbers" | **the numbers of the headline**: the contract of a setup and an assumption set, with the numbers of `goldilocksAdvert`. That Goldilocks meets the obligations of a chain shape (`ShapeObligations`, the premise of the review statement `ObligationsSufficient`) is not proved in the repository. The assumptions (`ContractAssumptions`) are `fgSlots ≥ 2` and, with signing and release gaps 0 and deep sources off, `2·fgSlots ≤ δ_t` and `6 ≤ δ_t`; in general signing and release waits are bounded by gaps `G` and `R`, the timeout is `2·finalSlots ≤ δ_t` with `finalSlots = ⌈(4·fgSlots + R + G)/4⌉`, and with deep sources on the depth meets `deep_final`. Available and stable alias `confirmed`; `Consensus.Goldilocks.Obligations.Test.Contract.schema_profile` checks the exact profile. The contract keeps the standard thresholds, `ahead = 5`, `η = 8k + 6`, proposer `hold = 1`, arming lag `4k + 6`, outage budget `4k − 5`, recovery delay `9`, catch-up `12`, committee look-ahead `5`, and the established latency and heal bounds. `Consensus.Goldilocks.Obligations.Test.Contract.meetsObligations_realizable_small` proves that the active regimes of the contract occur on five validators at a small population-binding setup; `Consensus.Goldilocks.Obligations.Test.Contract.not_obligationsAs_bft` and `Consensus.Goldilocks.Obligations.Test.Contract.not_obligationsAs_available` reject the other profiles at the population binding, for every contract | Obligations | `Consensus.Goldilocks.finalWindow`, `Consensus.Goldilocks.ContractAssumptions`, `Consensus.Goldilocks.ContractCoefficients`, `Consensus.Goldilocks.goldilocksContract`, `Consensus.Goldilocks.contract_coefficients` |
| — | CLAIMS §"The certified rows" | **Goldilocks is correct**: every setup with the stock quorum rule is always correct and correct when sleepy, and at every assumption set correct when healthy, with `OptimalFaultTolerance`. The sleepy and the healthy guarantees are proved in the layered model (`Consensus.Layers.Slots.TodayRun.engineSleepySafe`, `Consensus.Layers.Slots.TodayRun.engineSleepyLive`, `Consensus.Layers.Slots.TodayRun.enginePersists`, `Consensus.Layers.Slots.TodayRun.engineComplete`), the sleepy ones without a timing assumption; the guarantees on every run are proved from the rules of a run (`Consensus.Goldilocks.goldilocks_always`). It is the certified headline | Obligations | `Consensus.Goldilocks.GoldilocksCorrect`, `Consensus.Goldilocks.goldilocksCorrect` |

Modelling choices (`docs/decisions.md` §"Goldilocks model choices", the entries on the chain shape and the simulation):

- **The wire format and the digest are the refinement's.** composition.tex fixes the signatures and that the root is
  the digest of the content, not an encoding; the refinement chooses an `n`-independent encoding (the family fixes
  one body type for every parameter set), canonical objects, and a digest from the engine's hash with the genesis
  root as a parameter (the engine hashes only headers, so genesis, which has none, keeps its root; every other root
  is `taggedRoot g (hash header)`, which never equals `g`, so a `.digest` parent never names genesis and `RootOk`
  holds of every processed block by construction).
- **Blocks carry their payload's objects.** The engine releases an object only if it has seen everything it
  carries, and a reader's view is the closure of what it saw; carrying the canonical attestation and vote objects
  makes G1.5 (b) hold (the evidence is in the view) and lets a node carry on votes and attestations it saw. A
  delivery processes what a block carries only when the node accepts the block (`delivered`, `Refuses`): no handler
  runs for what a block-shaped object carries when it fails the wire checks, is of a future slot or is refused by
  the FG (SPEC `shared/composition.tex` §Blocks).
- **The node's tick is a duty, not the clock.** The engine's `clock` runs while asleep and only keeps the time; the
  spec's tick runs only awake (`tick_of_awake`), so it is the poll proposal step at the public times. The release
  of queued bodies is the shape's own, through poll steps; the two leading polls make a proposal carry only
  released objects (the spec has no release step).
- **The network premises' transport.** The engine reads an admission as an instantaneous send
  (`SendOrAdmitAt`); the deadlines are in the Regimes section's note "Network model vs the spec's
  premises".
- **The proposer selection is the run's.** The generic skeleton's proposer selection is per slot
  (`proposerSel : Slot → SelSpec n`); the Goldilocks skeleton sets it to `.sized 1` at every
  slot (the runtime has no proposer schedule), so a valid run selects one proposer
  per slot, named by `runProposer` (kind (a) witness `selValid_proposer`,
  `ConsensusLeanTest/Goldilocks/Refinement/Simulation.lean`; `selValid_exists` shows `SelValid` is satisfiable).
- **The simulating run is built from the engine run.** The simulation proof
  (`Lemmas/Simulation/`) does not choose the node run existentially: every event of an honest node is replayed
  through `Node.exec` on the node state the engine holds before it, and the handler's cuts with their post-states
  are the trace's cuts (`simTrace`); the cut map counts the cuts of the earlier events (`cutMap`). The trace's awake
  function is the environment's clamped to `[0, ∞)` and to the trace's horizon, so `awake_to` and
  `awake_in_horizon` hold by construction. The steps are named theorems, all proved: the shape's pure facts (`Shape`:
  the decoders invert the canonical objects, `conflicts` is E1/E2, `protects` passes blocks and votes), the engine
  side (`Steps`: the node state across each event, the clock, at most two bodies pending at a tick, a proposal
  carries only released objects, the digests cover a block's header), and one theorem per field of `GoldilocksRun` and `SimulatesAt` over the trace (`Run`); `simTraceAt_simulates`
  assembles them under growing faults (`Lemmas/Growing/Simulation/Simulates`).

## Exclusions

What the model leaves out, and why. The generic exclusions (equal weights, one `Δ`, no responsiveness claim, no transaction validity, …) are in
[`definition.md`](definition.md#scope). Goldilocks-specific ones are recorded where
they apply: each section's "Not transcribed" and modelling notes, and CLAIMS §"Lean status" (its notes give the
premises, read points and quantifiers where the Lean differs from the claims).
