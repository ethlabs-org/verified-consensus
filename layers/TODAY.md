# D3: which level a run of today's model maps to

No Lean. The names below are in `ConsensusLean/Instances/Goldilocks`. I checked that they exist and read their
statements, not whether their hypotheses hold in every setting where the map would need them.

**The level.** It does not exist yet. It joins D1 (frames), D2 (walk), S1 (giving up locks), E1 (fast locks) and E4 (the
ballot), at the paper level. E4 is the right ballot, because today's walk may enter any block of the current slot on the
head, while votes are taken from a proposal only if it is alone (`headEligible`, `OnlyProposal`). S2 and G2 would sit
between, since today's restart keeps locks and drops votes and results (`restart_state`).

**Reading a run off `NodeState`.** Start from the AC trace of the run (`goldilocks_ac_projection`).

| In a run of the level | In today's run |
| --- | --- |
| slot, delay `d` | time `4Δ·s + d·Δ`; the update of slot `s` is at `d = 6` |
| blocks | the honest blocks `U` of the run, ordered by `Anc U` |
| `seen v s d` | votes of pool `s` with a stamp up to `d`, each with its head's block |
| `vote`, `voters`, `awake` | `CastAt`; honest members of the slot that cast; joined from the start of the slot until its update |
| `result v s` | `saved s` right after the update (`saved_result`, `saved_after_update`) |
| own locks | the live `locks` of the state at the vote's read point |
| `Φ v s` | the frame of the call: `final = F`, `allowed` from `viableHeads` |
| finality record `f` | the chain states `σ` of the FG store. `leaving` are the votes in `prog`: for the target, and timeouts that name the entry |

**The rules, and what would give them.**

| Rule | Fact today |
| --- | --- |
| `tree`, `onParent` | `ACLocalRun.coherent`, `anc_total` |
| `genuine`: one vote of a voter, not forged | `one_vote_per_slot`, `honest_pool_not_equivocator`, `msg_unforgeable` |
| `keeps`, `joined`, `asleep` | `joined_keeps_votes`, `joined_awake`; for `asleep` none, it follows from how `awake` is read |
| `results` | `getConfirmation` by definition, `majority_chain`, `getConfirmation_eq_of_upper` |
| heads by a walk | `walkEnd_ghost`, `WalkEnd.unique`, `exists_isBest` |
| locks at the vote | `lock_selection_candidate_provenance`, `slow_lock_saved`, `locks_move_back`, `live_locks_chain`. They say that a lock is *below* a written one. The level asks for the exact place: none |
| `votes`, `proposes` | `tryVote_cast`, `voteBranchAt_spec`; for the proposal by definition of `acProposal` |
| `Good` | `sync_projection` with `SyncAC` for messages and blocks. That voters outnumber the others is a premise of each setting |
| heads agree in a good slot | `proposer_voters_agree`, `isBest_transfer` |
| `Known`: `root` | `finalized_monotone`, `accepted_finality_cached`. That it is the highest finalized block of the node's chains: none |
| `Known.limits` | `IsViable`, with one height of slack and the justified block |
| `fromLocks`, `inTime` | `attest_source` and `att_unforgeable` give the source and the time. With deep sources the source is below the anchor and need not be a lock |
| `Lawful` | proved from the rules of finality (`Check/Framed`), in place of the premise (K2) `heightLead` in `Compose.Clean` |
| two thirds for a height | `FGParams.certified`, field `leaves`: a height is left by a quorum for its entry, also by a timeout (`timesOut`) |

**What the level still lacks.** In the order in which I would add them:

1. Done in `Framed`: the height rule with one height of slack and the justified block. Left out: only target votes can justify
   a block, and a height that justifies nothing is left only after some time.
2. A head that must go on to an allowed block. Today the walk continues without a majority until it reaches a viable head,
   and votes stay inside the blocks received before the freeze (`voteDomain`).
3. The expiry of fast locks. Today it adds up over earlier fast locks (`fastExpiry`), so `Writer.life` must depend on the
   locks held.
4. Optimistic confirmation: a second time in the slot at which locks are written and output is given.
5. The output. Today it is the common part of a stored record and the head (`acConfirmed`), and not the result of a slot. This
   changes `Confirms`, so every level.
6. Done: votes for blocks that a node does not have (`Look`). They count as heard and support nothing.

The largest gap is not a feature but the exact place of locks: today's lemmas bound a lock from above, and the level computes
it. I would weaken the level's rule to "some block that ..." before proving more about today's model.
