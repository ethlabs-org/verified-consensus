# Witnessed timeout, Stage B: what the rule change breaks

Under the witnessed rule (`ChainState.CountsAt`: a timeout at a chain's current height counts
there whatever block it names; one timeout per height; E1′ and E4), the FG safety milestone M₁
(accountable safety G1.3, client safety G0.5) is proved without `sorry`. The rest of
`ConsensusLean` builds with 1 `sorry`, in `Lemmas/`. Seven headline theorems depend on
`sorryAx` through it; the axiom-pin tests that list them fail until it closes.

The forwarding envelope carries the wrappers of a block's witness roots, and the relay of `K`
(`forward_receipt_kept_at`, `received_forward_kept_before_of_released_at`) is proved without
`sorry` over it: every wrapper an honest node releases carries its witness wrappers
(`tick_released_forward_witnessed`, `delivery_released_forward_witnessed`).

## Open obligations (`sorry`, marked `STAGE-B` in the source)

| Group | Where | What is open |
|---|---|---|
| Frame geometry | `Compose/Run/FrameSourceGeometry.lean` (`frame_crossing_source_of`) | False under the rule: the honest member of a crossing quorum may be a timeout naming another block, whose row sources that block, not the crossed entry. Its callers are to be rerouted to the named-block form (fact N, `named_block_of_crossing`). |

Theorems whose axioms now include `sorryAx`: `goldilocks_continues`, `goldilocksCorrect`,
`goldilocksCorrectWithExcuses`, `meetsObligations`, `Obligations.Growing.sleepyGrowFinite`,
`Regimes.Growing.growSleepy` and `Regimes.Growing.optimisticInclusion`. Not affected: FG safety (M₁), `cacheAcceptance`, the
ePBS milestones.

G1.10 (entry counting) is closed by a restatement: (K1′) counts the timeouters at the entry's
height with its namers (`Store.timeouters`, entry-height pairs; docs/decisions.md "G1.10 counts
the timeouters"), so the FGStore trace bundle (`Store.Growing.fg_store_trace`) is free of `sorry`.

Healing is closed. Honest timeouts at an entry's height naming other blocks are handled by lemma N
(`Outcome/NoTimeout`: no honest timeout above `H_z` after a reset, since a node times out only
after a target for a different block), the client's refusals by `client_timeout_origin` and
`client_lock_permits`, and the timeout rows of a healing crossing by the relay of `K`
(`Generic.Service.kept`, docs/decisions.md "The generic healing service carries the relay of
`K`" and "Healing rows count timeouts at the height"). The engine run supplies that relay through
`kept_service_psync_at`, which reads `forward_receipt_kept_at`, so healing's headline theorems
wait on the witness-children item and on nothing else new in healing.

## Lemmas restated to what the rule makes true

- Progress bits come from timeouts at the height or votes on the entry:
  `Store.mem_foldl_prog`, `Store.step_prog` (with the attestation's height), new
  `Store.mem_foldl_target`; `FGStore/Window` `foldl_bits`, `rows_at` and `step_shape`;
  `FrameSourceGeometry` `prog_rows` and `crossing_quorum`; the `Named` invariants of
  `Healing/FG/CacheQuorum` and `Compose/Sleepy/Provenance` track target bits instead of progress
  bits.
- Leaving an entry needs honest names or honest timeouts at its height: `Store.entry_kept`,
  `honest_att_of_left`, `entry_kept` and `J_compatible_of_rows` (both healing copies).
- A crossing reads counting rows (timeouts at the height or votes on the entry):
  `Store.cross_of_counting_rows`; an honest proposal places a timeout row at its parent's height
  when the row's witness is in the proposer's `K` (`proposal_rows_placed`).
- Admission needs the gate's blocks in `K`: `Store.onBlock_of_transition`,
  `onBlock_accepts_of_accepted`, `Store.Growing.onBlock_of_held` and `receipt_kept_at` take the
  gate as a premise.
- `Record.createAtt_eq_none` lists the new refusals; new `heightPair_some_timeout`,
  `createAtt_some_timeout`.

Removed as false under the rule: `Store.gated_eq_Th_of_stateTransition` (both copies),
`Store.Reachable.gate_kept`, `Store.Reachable.gated_kept_anc`. The own proposal's gate (C0.3,
`Compose/Reach`) now follows from the proposer's filter on gated timeouts, without `sorry`.
