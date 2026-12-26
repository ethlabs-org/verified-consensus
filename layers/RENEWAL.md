# Where the renewal comes from

`Combined/TodayRecovery` proves that the chain recovers once it is *renewed*. This page says when that happens. Nothing
here is proved at the paper level, whose finality has no clock. Today's library proves the hard part.

## The conditions of `Renewed`, and what gives them today

| Condition | Source today | Status |
| --- | --- | --- |
| `good`: good slots since `g` | `Spec/Correct.Healthy`, by `Slots/Map.HealthyGood` | proved for a world with slots |
| `stayed`: voters were awake since `g` | `Healthy`: every honest validator is awake from the GST on | follows, not written down |
| `fresh`: honest votes above height `H` are new | `Healing.Growing.cutZ_lt_of_signAt` | today's theorem, link open |
| `raised`: a lock above height `H` | `Obligations.Growing.healthy_preparation_reset_at` | today's theorem, link open |
| fewer than a third offended | `Healthy` at `β = 1/3` | follows, not written down |

`H` is today's `H_z` (`Healing.Growing.HZ`): the greatest height that an honest node knew by the cut
`c_z = t_{slot(GST) + 3}`. An honest vote above `H_z` was signed after the cut, and by the *reset* `a` the first honest
validator has signed a vote for height `H_z + 1` (`Healing.Growing.IsReset`). It signs only with the block of a fast lock
that it holds, as deep sources are off by default. That lock is `raised`.

`fresh` asks for votes from slot `g + 2k - 2` on, and the cut is only three slots after the GST. So apply both theorems
with a later GST, in slot `g + 2k - 4`. A run that is healthy from one time on is healthy from any later one.

## What today's theorem needs

`healthy_preparation_reset_at` rests on `Generic.exists_reset_within`. Its premises, in words:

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

With `k` the lock window and `X` the gap between leaders, the theorem gives

    a ≤ ready + (32k + 40X + 24δ_t + 40 + 5G)·Δ

That is `8k + 10X + 6δ_t + 15` slots after the GST, plus `5G/4` for the wait to sign. For `k = 2`, `X = 1`, `δ_t = 6` and
`G = 0` this is 77 slots. It is a bound for the worst case. The claims paper reports at most 38 delays, about 10 slots,
in its simulations (HR.3).

The paper level then waits `2k - 2` slots more until it is safe again (`Settled`). Today's proof waits `2k + 5` slots
(`goldilocks_heal_after_reset`), because it speaks of proposals and of nodes that catch up.

## What the link still has to show

* Today's heights are the paper's: a vote signed for height `h` names a source of height `h`.
* The lock with which a validator signs is held at the paper level in the same slot. A vote signed before the count of
  its slot belongs to the slot before.
* The premises hold with the later GST, in particular the leaders until the later heal point.
