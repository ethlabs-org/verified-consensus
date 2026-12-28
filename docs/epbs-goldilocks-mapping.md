# ePBS Goldilocks claims and their Lean statements

The references are the G-numbered paragraphs of [claims.tex](../specs/epbs-goldilocks/tex/claims.tex).
Each row names a proposition, not a proof. The first seven are protocol claims; the last three
are conditional economic milestones and are not correctness assumptions.

| Reference | Rule or read | Statement |
| --- | --- | --- |
| G4(a) | Direct family on every valid run; recurrence requires a ready proposer at every offset, not a successful proposal | `Consensus.EpbsGoldilocks.EpbsGoldilocksSafe` for safety; certified headline `Consensus.EpbsGoldilocks.EpbsCorrect` (the guarantees on every run and the sleepy ones for every parameter set with the stock rule; the healthy ones if `3 · fgSlots ≤ timeout`), with its regimes `Consensus.EpbsGoldilocks.EpbsRegimesOccur`; with a changing validator set the certified `Consensus.EpbsGoldilocks.EpbsDynamicCorrect`. Transactions and requests to join or leave travel only in payloads, and the text promises that they get in if good slots recur (`Consensus.EpbsGoldilocks.GoodSlotsOn`); requests are in `Consensus.EpbsGoldilocks.EpbsRequestsRun`. That good slots occur is `Consensus.EpbsGoldilocks.GoodSlotsOccur`, a part of the regimes statement and of the one with a changing set |
| G4(b) | Refined beacon read with its bound parent status: every drain-covered Healthy read from 6Δ, Sleepy at 6Δ, optimistic before 2Δ. If an honest node holds the binding envelope by Δ, FULL at 10Δ or optimistically before 6Δ under the respective next-slot premises | `Consensus.EpbsGoldilocks.HonestProposalIncludedConfirmed` |
| G4(c) | G4(a), G4(b) and payment erasure; no PTC participation floor | `Consensus.EpbsGoldilocks.OracleBoundedPtcImmunity` |
| G4(c), erasure | Erase payment evidence but retain the root; AC actions commute and FG projection, confirmed block and head are unchanged | `Consensus.EpbsGoldilocks.PaymentNonInterference` |
| G5(a) | Every FULL on the honest confirmed prefix, including implicit parent bindings and carried locks, has its binding envelope received by the reader at the read time | `Consensus.EpbsGoldilocks.ConfirmedFullAncestorsAvailable` |
| G5(b), next slot | Honest parent binding to FULL at s+1 implies the proposer received the parent's binding envelope, whether the PTC or the proposer's own HEAD view chose FULL | `Consensus.EpbsGoldilocks.NextProposalFullAvailable` |
| G5(b), later | Every FULL ancestor, in the honest proposer's frame, of a proposal at s+2 or later has its binding envelope received by the proposer | `Consensus.EpbsGoldilocks.LaterProposalRejectsUnavailableFull` |
| G1 | The waiting builder releases for its first qualifying root. Under fast hop and retained viability, early FULL under next-slot optimism; FULL and one debit at each ready read from 10Δ if the FG drain for s+1 holds through that read. Under the message rules it promises little until `AlignedStart`'s `seen` clause is restricted to objects the node handled (a signed object recorded even though refused can keep `AlignedStart` false at later slots, when two nodes ready at slot start differ on it); whoever revives payments must fix that first. | `Consensus.EpbsGoldilocks.WaitingRevealCanonicalFull` |
| G2 | Synchronous builder ingress below the release threshold and erased HEAD keys: no signed payload or debit on either ledger | `Consensus.EpbsGoldilocks.WaitingNoReleaseNoCharge` |
| G3 | A solvent header bid, bounded C1 ingress and a timely canonical carrier opportunity in s+1 or s+2 imply carrier extension. Each honest read from 14Δ gives one proposer credit if the FG drain for s+1 (the slot after the original proposal) holds through that read. Under the message rules it promises little until `AlignedStart`'s `seen` clause is restricted to objects the node handled (a signed object recorded even though refused can keep `AlignedStart` false at later slots, when two nodes ready at slot start differ on it); whoever revives payments must fix that first. | `Consensus.EpbsGoldilocks.HonestProposerPaid` |

The safety part of G4(a) is proved without premises as `Consensus.EpbsGoldilocks.Correct.safe_of_valid`: its network
service premise holds of every valid run (`Consensus.EpbsGoldilocks.regimeService_of_valid`). With liveness it is certified
by the comparator as `Consensus.EpbsGoldilocks.EpbsCorrect` (`Challenge.lean`).

One side property is outside these claims: what a healed run keeps when validators fall asleep or are
compromised afterwards. It is `Consensus.EpbsGoldilocks.EpbsContinues`, proved as
`Consensus.EpbsGoldilocks.epbs_continues`; that such runs exist is `Consensus.EpbsGoldilocks.EpbsHandoverOccurs`,
proved as `Consensus.EpbsGoldilocks.epbs_handover_occurs`. Neither is certified.

G4(b) is proved as `Consensus.EpbsGoldilocks.honestProposalIncludedConfirmed` from its rows: the
regular beacon read (`Consensus.EpbsGoldilocks.Correct.healthyBeacon` on the Healthy branch,
`Consensus.EpbsGoldilocks.Batch.sleepyBeacon` on the Sleepy branch), the optimistic beacon read
(`Consensus.EpbsGoldilocks.Correct.optimisticBeacon`), the optimistic FULL read
(`Consensus.EpbsGoldilocks.Batch.optimisticFull`) and the regular FULL read
(`Consensus.EpbsGoldilocks.Batch.regularFull`). G4(c) is proved as
`Consensus.EpbsGoldilocks.oracleBoundedPtcImmunity`, the conjunction of G4(a), G4(b) and
`Consensus.EpbsGoldilocks.payment_non_interference`.

Neither regular beacon row assumes prompt votes. The FULL rows require next-slot HEADs extending
FULL, regardless of the builder's honesty or the PTC tally. Only the optimistic rows assume that
prompt votes reach each ready reader's resolved support before the cutoff. The drain supplies
the reset and timing bounds; Healthy gives network service, catch-up and the restart bound.

The optimistic readers in G1 and G4(b) have Goldilocks `OptimisticInclusion`'s scope:
ready at the cutoff and awake and AC-joined throughout the closed window ending there.
The window is [ts(s), ts(s)+2Δ] for the G4(b) beacon and [ts(s+1), ts(s+1)+2Δ] for
FULL in both claims. AC-joined means no restart or a last restart at or before the
previous slot's start. The earlier confirmed read occurs strictly before the cutoff.

G1 does not establish retained viability or FG finality. G4(b) makes no payload promise for
the external block itself. At slot s the beacon can confirm the status of its **parent**; its own
status cannot confirm in s. G5 concerns payload receipt at the reader or proposer, not a
reconstruction algorithm or an unconditional guarantee about the PTC.
