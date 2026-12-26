# Where the renewal comes from

`Combined/TodayRecovery` proves that the chain recovers once it is *renewed*. `Slots/TodayRenewal` proves that a healthy
run of today's Goldilocks is renewed in time, in the words of today's model. The step between the two is still open.
At the paper level alone nothing can be proved about when it happens, because its finality has no clock.

## The conditions of `Renewed`, and what gives them today

| Condition | Source today | Status |
| --- | --- | --- |
| `good`: good slots since `g` | `Spec/Correct.Healthy`, by `Slots/Map.HealthyGood` | proved for a world with slots |
| `stayed`: voters were awake since `g` | `Healthy`: all honest validators are awake from the GST on | not written down |
| `later`, `fresh`, `raised` | `Slots.Today.Renewed` | proved for today's runs (`todayRenews`) |
| fewer than a third offended | `Healthy` at `β = 1/3` | not written down |

`H` is today's `H_z` (`Healing.Growing.HZ`): the greatest height that an honest node knew by the cut
`c_z = t_{slot(GST) + 3}`. An honest vote above `H_z` was signed after the cut (`cutZ_lt_of_signAt`). By the *reset* `a`
the first honest validator has signed a vote for height `H_z + 1` (`Healing.Growing.IsReset`), and it did so with the
block of a live fast lock. That lock is `raised`.

The paper level needs votes from slot `g + 2k - 2` on, and the cut is only three slots after the GST. So the proof uses
today's theorems with a later GST, the start of slot `s₀ + 2k - 4`, where `s₀` is the first slot that starts when readers
are ready. A run that is healthy from one time on is healthy from any later one.

**The leaders suffice.** They are given from the original ready time until the original heal point. Seen from the original
GST, the later one costs up to `8k + 7` delays, and `contract_heal` leaves `8k + 4δ_t + 4X + 16` after the reset bound. The
proof uses `reset_premises_of_proposal_gap_at`, which needs leaders until that bound. `healthy_preparation_reset_at` asks
for them until the later heal point, which they need not reach.

**Deep sources are covered**, if their depth admits `X`. A validator without a recent fast lock may then sign for an old
block. That block is at or below its highest live lock or its finalized block, so `fresh` holds. When the first vote above
`H` is signed, no block that high is old enough yet, so `raised` holds too.

## What today's theorem needs

The reset comes from `Generic.exists_reset_within`. Its premises, in words:

1. **Network.** Messages and blocks arrive within one delay after the GST. Finality votes are slow messages and arrive
   within `4·fgSlots - 6` delays, at least 2 (`ContractAssumptions.fgDelay`).
2. **Validators.** All honest ones are awake from the GST on, and none restarts. Fewer than a third of all validators and
   fewer than half of each committee are faulty.
3. **Leaders.** Every `X` slots in a row have an honest proposer that is ready and stays honest until the votes of its
   slot (`Generic.ProposalGap`, from `LedOn`), from `ready = GST + 19Δ + 1` until the heal point. One leader is not
   enough: the proof needs several rounds, each a leader's block that gets into all chains.
4. **Parameters.** The timeout pays for the slow votes: `6Δ + G·Δ + ΔF ≤ 4Δ·δ_t`, with `G` the longest wait for a turn to
   sign, and `ΔF` the delay of a vote with the wait for its release. Hashes do not collide.

`HealthyRun.healedSafe` has the same premises 1 to 3, so the paper level asks for nothing that today does not.

## How long it takes

With `k` the lock window and `X` the gap between leaders, `todayRenews` gives

    a ≤ start of slot s₀ + (40k + 40X + 24δ_t + 5G + 43)·Δ + 1

That is `10k + 10X + 6δ_t + 11` slots after `s₀`, plus `5G/4` for the wait to sign. For `k = 2`, `X = 1`, `δ_t = 6` and
`G = 0` this is 77 slots, and `s₀` starts less than 6 slots after the GST. It is a bound for the worst case. The claims
paper reports at most 38 delays, about 10 slots, in its simulations (HR.3).

The paper level then waits `2k - 2` slots more until it is safe again (`Settled`). Today's proof waits `2k + 5` slots
(`goldilocks_heal_after_reset`), because it speaks of proposals and of nodes that catch up.

## What the link still has to show

* An honest vote on a chain was signed by its validator: today's `held_att_signed`.
* Today's heights, locks and finalized blocks are the paper's. A vote signed before the count of its slot belongs to the
  slot before. `todayRenews` leaves one slot of room for this.
* Optimistic confirmation, on by default, writes locks that the paper level does not have.
