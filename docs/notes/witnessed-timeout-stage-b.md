# Witnessed timeout, Stage B: what the rule change breaks

Under the witnessed rule (`ChainState.CountsAt`: a timeout at a chain's current height counts
there whatever block it names; one timeout per height; E1′ and E4), the FG safety milestone M₁
(accountable safety G1.3, client safety G0.5) is proved without `sorry`. The rest of
`ConsensusLean` builds with 15 `sorry`s, all in `Lemmas/`, in four groups. Eight headline
theorems now depend on `sorryAx`; the axiom-pin tests that list them fail until the groups close.

## Open obligations (`sorry`, marked `STAGE-B` in the source)

| Group | Where | What is open |
|---|---|---|
| Witness provenance | `Growing/Simulation/Forward/Accepted.lean` (`released_forward_witnesses_carried`) | The envelope now carries witness children and the relay `forward_receipt_kept_at` is proved over it. Open: a wrapper an honest node released carries, for every witness root of its block (against the signer's kept state of the parent after its admission cut), a wrapper of that root signed by the node and stamped no later. It follows from the queue construction, the gate (witness roots kept before admission), `WrappersCover` and `WrappersDecoded`, once the queue-time node is identified with the trace state. |
| Entry counting (G1.10) | `FGStore/Entries.lean` (3) | A timeout at an entry's height counts whatever it names, so its signer must join the namers: the FGStore trace statement is to be restated with namers ∪ timeouters. |
| Frame geometry | `Compose/Run/FrameSourceGeometry.lean` (`frame_crossing_source_of`) | The honest member of a crossing quorum may be a timeout naming another block, whose row sources that block, not the crossed entry. |
| Healing | `Healing/LocalSources.lean` (1), `Growing/Healing/Clean/HeldRoots.lean` (3), `Growing/Healing/Outcome/LeftEntry.lean` (2), `Growing/Healing/Window/ProposalViable.lean` (1), `Growing/Healing/RowService.lean` (1), `Generic/HealingLeaves.lean` (2) | Honest timeouts at an entry's height naming other blocks; the client's new refusals (after its one timeout at a height, or a timeout after a finality pair there); a finality pair carried by such a timeout, included by a proposer only with its witness in `K`. |

Theorems whose axioms now include `sorryAx`: `goldilocks_continues`, `goldilocksCorrect`,
`goldilocksCorrectWithExcuses`, `meetsObligations`, `Obligations.Growing.sleepyGrowFinite`,
`Regimes.Growing.growSleepy`, `Regimes.Growing.optimisticInclusion`, and the FGStore trace
bundle (`Store.Growing.fg_store_trace`). Not affected: FG safety (M₁), `cacheAcceptance`, the
ePBS milestones.

## Lemmas restated to what the rule makes true

- Progress bits come from timeouts at the height or votes on the entry:
  `Store.mem_foldl_prog`, `Store.step_prog` (with the attestation's height), new
  `Store.mem_foldl_target`; `FGStore/Window` `foldl_bits`, `rows_at` and `step_shape`;
  `FrameSourceGeometry` `prog_rows` and `crossing_quorum`; the `Named` invariants of
  `Healing/FG/CacheQuorum` and `Compose/Sleepy/Provenance` track target bits instead of progress
  bits.
- Leaving an entry needs honest names or honest timeouts at its height: `Store.entry_kept`,
  `honest_att_of_left`, `entry_kept` and `J_compatible_of_rows` (both healing copies).
- Admission needs the gate's blocks in `K`: `Store.onBlock_of_transition`,
  `onBlock_accepts_of_accepted`, `Store.Growing.onBlock_of_held` and `receipt_kept_at` take the
  gate as a premise.
- `Record.createAtt_eq_none` lists the new refusals; new `heightPair_some_timeout`,
  `createAtt_some_timeout`.

Removed as false under the rule: `Store.gated_eq_Th_of_stateTransition` (both copies),
`Store.Reachable.gate_kept`, `Store.Reachable.gated_kept_anc`. The own proposal's gate (C0.3,
`Compose/Reach`) now follows from the proposer's filter on gated timeouts, without `sorry`.
