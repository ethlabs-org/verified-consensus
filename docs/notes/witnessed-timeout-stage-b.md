> **Paused (2026-12-11).** Work on the witnessed timeout is paused at the protocol owner's request. This
> branch is the rebase onto main 4e5090aa9d, not restacked: groups 1–6 are done, nothing outside ePBS has a
> `sorry`, ePBS proofs are not ported, and no full-tier check has run. The witnessed rule is not adopted;
> main keeps the targeted rule. Before resuming: restack, a fresh-tree dynasty const-diff and axiom check, a
> decision on ePBS (port it or keep it on the targeted rule), the healing timing form, review and fidelity
> read-back of the rebased head, and the full tier.

# Witnessed timeout, Stage B: what the rule change breaks

Under the witnessed rule (`ChainState.CountsAt`: a timeout at a chain's current height counts
there whatever block it names; one timeout per height; E1′ and E4), the FG safety milestone M₁
(accountable safety G1.3, client safety G0.5) is proved without `sorry`, and so is the rest of
`ConsensusLean`: no theorem depends on `sorryAx`.

The forwarding envelope carries the wrappers of a block's witness roots, and the relay of `K`
(`forward_receipt_kept_at`, `received_forward_kept_before_of_released_at`) is proved without
`sorry` over it: every wrapper an honest node releases carries its witness wrappers
(`tick_released_forward_witnessed`, `delivery_released_forward_witnessed`).

## Frame geometry: the named block of a crossing row

The old frame fact (`frame_crossing_source_of`: the honest member of a crossing quorum names the
crossed entry) is false under the rule: a progress quorum may consist of timeouts naming other
blocks (`ConsensusLeanTest/Goldilocks/FG/WitnessedCrossing`). It is replaced by its named-block
form (`FrameGeometry.frame_named_source_of`, `frame_named_above`; main's fact N on the Spec's
stores read with `K`, `witnessedRead_run`), with sources keyed on the row's height (`RowsFrom`;
docs/decisions.md "The frame geometry reads the named block of a crossing row"). The
justification's source comes from an honest target vote of the justification quorum
(`justified_honest_source_of`, statement unchanged). The viability steps read the named block the
way main's `held_candidate_of_rows` does: `FrameViability`, the healing read
(`Healing/Frontier/Rows`, `rowsFrom_of`), the live reader, and the outage restored votes, which
now go through the witnessed G4 (`Outage/Witnessed`) in both Hi and Lo; G3′ is removed.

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
