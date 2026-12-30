# ePBS Goldilocks claims and their Lean statements

The references are the G-numbered paragraphs of [claims.tex](../specs/epbs-goldilocks/tex/claims.tex).
Each row names a proposition, not a proof. The first seven are protocol claims; the last three
are conditional economic milestones and are not correctness assumptions.

| Reference | Rule or read | Statement |
| --- | --- | --- |
| G4(a) | Direct family on every valid run; recurrence requires a ready proposer at every offset, not a successful proposal | certified headline `Consensus.EpbsGoldilocks.EpbsCorrect` (the guarantees on every run and the sleepy ones for every parameter set with the stock rule; the healthy ones if `3 · fgSlots ≤ timeout`), with its regimes `Consensus.EpbsGoldilocks.EpbsRegimesOccur`; with a changing validator set the certified `Consensus.EpbsGoldilocks.EpbsDynamicCorrect`. Transactions and requests to join or leave travel only in payloads, and the text promises that they get in if good slots recur (`Consensus.EpbsGoldilocks.GoodSlotsOn`); requests are in `Consensus.EpbsGoldilocks.EpbsRequestsRun`. That good slots occur is `Consensus.EpbsGoldilocks.GoodSlotsOccur`, a part of the regimes statement and of the one with a changing set |
| G4(b) | The block of an honest proposer that is ready when the slot starts and honest one delay later: seen by every ready user from 6Δ on after healing and in a sleepy run, and before 2Δ if less than a quarter of the committee is faulty. With its payload, if the next committee votes for it: from 10Δ on, and before 6Δ if less than a quarter of that committee is faulty | `Consensus.Layers.Slots.EpbsRun.ProposalIncluded` |
| G4(c) | G4(a), G4(b) and payment erasure; no PTC participation floor | `Consensus.Layers.Slots.EpbsRun.NotUpToCommittee` |
| G4(c), erasure | Erase payment evidence but retain the root; AC actions commute and FG projection, confirmed block and head are unchanged | `Consensus.EpbsGoldilocks.PaymentNonInterference` |
| G5(a) | Every FULL on the honest confirmed prefix, including implicit parent bindings and carried locks, has its binding envelope received by the reader at the read time | `Consensus.EpbsGoldilocks.ConfirmedFullAncestorsAvailable` |
| G5(b), next slot | Honest parent binding to FULL at s+1 implies the proposer received the parent's binding envelope, whether the PTC or the proposer's own HEAD view chose FULL | `Consensus.EpbsGoldilocks.NextProposalFullAvailable` |
| G5(b), later | Every FULL ancestor, in the honest proposer's frame, of a proposal at s+2 or later has its binding envelope received by the proposer | `Consensus.EpbsGoldilocks.LaterProposalRejectsUnavailableFull` |
| G1 | The waiting builder releases for its first qualifying root. Under fast hop and retained viability, early FULL under next-slot optimism; FULL and one debit at each ready read from 10Δ if the FG drain for s+1 holds through that read. Under the message rules it promises little until `AlignedStart`'s `seen` clause is restricted to objects the node handled (a signed object recorded even though refused can keep `AlignedStart` false at later slots, when two nodes ready at slot start differ on it); whoever revives payments must fix that first. | `Consensus.EpbsGoldilocks.WaitingRevealCanonicalFull` |
| G2 | Synchronous builder ingress below the release threshold and erased HEAD keys: no signed payload or debit on either ledger | `Consensus.EpbsGoldilocks.WaitingNoReleaseNoCharge` |
| G3 | A solvent header bid, bounded C1 ingress and a timely canonical carrier opportunity in s+1 or s+2 imply carrier extension. Each honest read from 14Δ gives one proposer credit if the FG drain for s+1 (the slot after the original proposal) holds through that read. Under the message rules it promises little until `AlignedStart`'s `seen` clause is restricted to objects the node handled (a signed object recorded even though refused can keep `AlignedStart` false at later slots, when two nodes ready at slot start differ on it); whoever revives payments must fix that first. | `Consensus.EpbsGoldilocks.HonestProposerPaid` |

G4(a) is certified as `Consensus.EpbsGoldilocks.EpbsCorrect` (`Challenge.lean`) and proved from the layered model
(`layers/CERTIFIED-EPBS.md`).

One side property is outside these claims: what a healed run keeps when validators fall asleep or are
compromised afterwards. It is `Consensus.EpbsGoldilocks.EpbsContinues`, proved as
`Consensus.Layers.Slots.EpbsRun.epbsContinues`; that such runs exist is `Consensus.EpbsGoldilocks.EpbsHandoverOccurs`,
proved as `Consensus.EpbsGoldilocks.epbs_handover_occurs`. Neither is certified.

G4(b) is proved as `Consensus.Layers.Slots.EpbsRun.proposalIncluded` (`layers/ConsensusLeanLayers/Slots/EpbsIncludes`). It asks no fact about
locks: that the run has healed is the condition of the certified statement (`Consensus.Layers.Slots.EpbsRun.HealedBy`). G4(c) is proved as
`Consensus.Layers.Slots.EpbsRun.notUpToCommittee`, the conjunction of G4(a), G4(b) and
`Consensus.EpbsGoldilocks.payment_non_interference`.

The optimistic readers in G1 are
ready at the cutoff and awake and AC-joined throughout the closed window ending there.
The window is [ts(s+1), ts(s+1)+2Δ]. AC-joined means no restart or a last restart at or before the
previous slot's start. The earlier confirmed read occurs strictly before the cutoff.

Proved, no example: G2, and what G1 and G3 say about reads after the FG drain.

G1 does not establish retained viability or FG finality. G4(b) makes no payload promise for
the external block itself. At slot s the beacon can confirm the status of its **parent**; its own
status cannot confirm in s. G5 concerns payload receipt at the reader or proposer, not a
reconstruction algorithm or an unconditional guarantee about the PTC.
