# D3. The way to today's certified model (blank-slate structure)

On paper only. Lean names are from `docs/goldilocks-mapping.md` and `ConsensusLean/Instances/Goldilocks/Spec`;
I read the listed claims of each statement, not the statements themselves, unless said.

## The level that a run of today's Goldilocks maps to

No level of this prototype yet. It is one text with: the memory, sleep and restart of **S2**; the frame of **D1**;
the count and the walk of **D2**; fast locks (**E1**) that move back (**S1**); and the network of **G2**. D1 and
D2 are separate members of the law-only family here, so this level is a further member, written once more. Its
claims are those of D1.

Still missing in every level: confirmation before the end of a slot (the optimistic chain of A0.3), a restart
that keeps `latest_confirmed` as well as the locks (A0.7), concrete committees and proposers (roles and the
selection), signatures and objects, transactions (the levels speak of blocks), a changing validator set on the
chain, and ePBS beyond the type of blocks.

## How a run is read

| Level | Today |
|---|---|
| slot | `sp.slot t` of the schedule (`Spec/AC/Schedule`) |
| blocks, `≤` | the blocks of the frame's tree and ancestry in it (`Spec/Frame`, `Spec/Common/Tree`) |
| votes seen after `d` delays | the entries of `ACState.pool s` whose stamp (`voteStamp`) is at most `d` delays after the slot's start |
| result | what `Spec/AC/Confirmation` confirms at the slot's confirmation time |
| locks, last slot | `ACState`'s locks, each a `Lock` with its `expiry` (`liveLocks`) |
| finalized, allowed | `Frame`: its finalized block and the blocks on which a head may stop |
| record of finality | the store `Σ` and the chain states `σ[B]` (`Spec/FG`) |
| voters / others | selected for the slot's vote role and `ACState.joined` / selected and faulty or not joined |
| awake, restart | the environment's awake profile over the slot's window; the engine's restart event |

## Rule by rule: the fact that would give it

| Rule of the level | Fact today |
|---|---|
| blocks form a tree | `Store.LinkedFromGenesis`, `FrameOK` |
| only members vote, one vote each | `AC.OneVotePerSlot` (A0.8), and the engine accepts only signers selected for the role |
| a node forgets no vote | A0.1 (pool admission and stamps), within one awake stretch |
| restart keeps locks, loses votes | `AC.RestartS…` (A0.7) |
| the result is the highest majority block at or above the finalized block | **none in this form**; A0.3 has the supporters and the majority chain |
| a lock is written after `k` results, with a last slot | **none in this form**; the rule is `addLocks` in `Spec/AC/Locks` |
| locks on one chain, allowed, moving back, moving once | `AC.…` of A0.4 (a)–(e), `AC.LockToTip` (A0.5) |
| the head is the walk | **none in this form**; `getHead` in `Spec/AC/ForkChoice`, A0.3 |
| one good slot (`StepLaws` of `Carry`) | `AC.Growing.ACSteps` (A1.1–A1.5, A1.8), not compared statement by statement |
| the frame only moves up, allowed blocks at or above the finalized one | `FrameStep`, `FrameRetention`, `Store.AcceptIsFrameStep`, `Store.FrameRealization`, C0.2 |
| the finalized block is voted for; what was found is allowed | **none found** |
| the rules of finality (leave, finalize) | `FG.ChainInvariants`, `FG.HeightStep` |
| accountable safety | `FG.FGSafety`, `FG.ClientSafety` |
| finality votes only for locked blocks | A0.4 (f), `Compose.ComposeInterfaceStatements` (C0.1) |
| a good slot, an outage | **none**: today's proofs go from the regimes of `Spec/Correct` to the guarantees directly; a map from `PSync` and `SleepyOn` to good slots does not exist |
| the claims | `GoldilocksCorrect` |

## What this means

The engine side is settled: `Engine.correct_iff` makes today's statement the generic one. The gap is between the
engine's run and the slot levels: the regimes have no slot form, and four rules have no fact in the form a level
needs. The facts about locks and the frame exist and are stronger than the levels need.
