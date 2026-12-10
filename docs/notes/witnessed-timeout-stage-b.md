# Witnessed timeout, Stage B: what the rule change breaks

Under the witnessed rule (`ChainState.CountsAt`: a timeout at a chain's current height counts
there whatever block it names; one timeout per height; E1′ and E4), the FG safety milestone M₁
(accountable safety G1.3, client safety G0.5) is proved without `sorry`. The rest of
`ConsensusLean` builds with 11 `sorry`s, all in `Lemmas/`, in two groups. Seven headline
theorems now depend on `sorryAx`; the axiom-pin tests that list them fail until the groups close.

The forwarding envelope carries the wrappers of a block's witness roots, and the relay of `K`
(`forward_receipt_kept_at`, `received_forward_kept_before_of_released_at`) is proved without
`sorry` over it: every wrapper an honest node releases carries its witness wrappers
(`tick_released_forward_witnessed`, `delivery_released_forward_witnessed`).

## Open obligations (`sorry`, marked `STAGE-B` in the source)

| Group | Where | What is open |
|---|---|---|
| Frame geometry | `Compose/Run/FrameSourceGeometry.lean` (`frame_crossing_source_of`) | The honest member of a crossing quorum may be a timeout naming another block, whose row sources that block, not the crossed entry. |
| Healing | `Healing/LocalSources.lean` (1), `Growing/Healing/Clean/HeldRoots.lean` (3), `Growing/Healing/Outcome/LeftEntry.lean` (2), `Growing/Healing/Window/ProposalViable.lean` (1), `Growing/Healing/RowService.lean` (1), `Generic/HealingLeaves.lean` (2) | Honest timeouts at an entry's height naming other blocks; the client's new refusals (after its one timeout at a height, or a timeout after a finality pair there); a finality pair carried by such a timeout, included by a proposer only with its witness in `K`. |

Theorems whose axioms now include `sorryAx`: `goldilocks_continues`, `goldilocksCorrect`,
`goldilocksCorrectWithExcuses`, `meetsObligations`, `Obligations.Growing.sleepyGrowFinite`,
`Regimes.Growing.growSleepy` and `Regimes.Growing.optimisticInclusion`. Not affected: FG safety (M₁), `cacheAcceptance`, the
ePBS milestones.

G1.10 (entry counting) is closed by a restatement: (K1′) counts the timeouters at the entry's
height with its namers (`Store.timeouters`, entry-height pairs; docs/decisions.md "G1.10 counts
the timeouters"), so the FGStore trace bundle (`Store.Growing.fg_store_trace`) is free of `sorry`.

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
