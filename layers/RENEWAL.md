# Where the renewal comes from

`Combined/TodayRecovery` proves that the chain recovers once it is *renewed*. `Slots/TodayRenewal` proves that a healthy
run of today's Goldilocks is renewed in time, in the words of today's model. `Slots/TodayRunRecovery` joins the two, and it is
proved: a healthy run of today's engine with leaders recovers in time (`EngineRecovers`).
At the paper level alone nothing can be proved about when it happens, because its finality has no clock.

## The conditions of `Renewed`, and what gives them today

| Condition | Source today | Status |
| --- | --- | --- |
| `good`: good slots since `g` | `Spec/Correct.Healthy`, by `Slots/Map.HealthyGood` | proved for a world with slots |
| `stayed`: who is awake was awake for all votes since `g` | `Healthy`, by `Slots/Map.HealthyStays` | proved for a world with slots, for nodes awake until the count |
| `old`, `raised` | `Slots.Today.Renewed` | proved for today's runs (`todayRenews`) |
| votes only below a lock or the root (`Tied.signed`) | `Slots.Today.Signed` | proved for all valid runs of today without a hash collision (`todaySigns`) |
| fewer than a third offended | `Healthy` at `β = 1/3` | proved for today's runs (`fewOffend`) |

`H` is today's `H_z` (`Healing.Growing.HZ`): the greatest height that an honest node had by the cut
`c_z = t_{slot(GST) + 3}`. By the *reset* `a` the first honest validator has signed a vote for height `H_z + 1`
(`Healing.Growing.IsReset`), and it did so with the block of a live fast lock. That lock is `raised`.

**No lock from before slot `g` matters.** A node finds only a block that it has. So a lock above `H` rests on slots from
`g` on, and an honest vote above `H` was signed for such a lock. How long old locks last plays no part, and the chain is
safe from slot `a` on.

**The start is moved.** No node may have a block above `H` before the votes of slot `g` have arrived. For `g = s₀`, the
first slot that starts when readers are ready, the cut must come after slot `s₀`. So the proof uses today's theorems with
a GST at the start of slot `s₀ - 2`. A run that is healthy from one time on is healthy from any later one. The leaders are
given from the original ready time until the original heal point, and that covers the whole search.

**Nobody wakes up late.** `stayed` is about all awake nodes. A node that slept while the block of `raised` got its lock may
still hold a lock against it, and would then output nothing. In a healthy run every honest validator is awake from the GST
on, so an honest node that is awake in a good slot was awake in all good slots before.

Only the votes matter here. A node may vote and then sleep through the count: it has moved its locks with the vote, and
without a count it writes no new ones. So `stayed` asks only that who is awake 4 delays into a slot, when it may propose,
was awake for the vote after each earlier good slot. A node that sleeps earlier may still have signed for finality, and
`Tied.signed` covers that.

**Deep sources are covered**, if their depth admits `X`. A validator without a recent fast lock may then sign for an old
block. That block is at or below its highest live lock or its finalized block, so `Signed` holds. When the first vote above
`H` is signed, no block that high is old enough yet, so `raised` holds too.

## What today's theorem needs

The reset comes from `Generic.exists_reset_within`. Its premises, in words:

1. **Network.** Messages and blocks arrive within one delay after the GST. Finality votes are slow messages and arrive
   within `4·fgSlots - 6` delays, at least 2 (`ContractAssumptions.fgDelay`).
2. **Validators.** All honest ones are awake from the GST on, and none restarts. Fewer than a third of all validators and
   fewer than half of each committee are faulty.
3. **Leaders.** Every `X` slots in a row have an honest proposer that is ready and stays honest until the votes of its
   slot (`Generic.ProposalGap`, from `LedOn`), from `ready = GST + C·Δ + 1` (`C` is the certified catch-up) until the heal point. One leader is not
   enough: the proof needs several rounds, each a leader's block that gets into all chains.
4. **Parameters.** The timeout pays for the slow votes: `6Δ + G·Δ + ΔF ≤ 4Δ·δ_t`, with `G` the longest wait for a turn to
   sign, and `ΔF` the delay of a vote with the wait for its release. Hashes do not collide.

`HealthyRun.healedSafe` has the same premises 1 to 3, so the paper level asks for nothing that today does not.

## What users get from it

`EngineLive` (`Slots/TodayRunRecoveryLive`, proved): after recovery, what users gave to awake honest nodes by the start of
slot `s` is on the chain of a block that every awake node confirms from the count of slot `s + X` on, so within `4X + 10`
delays. This is about what nodes confirm. `EngineShownLive` (`Slots/TodayRunShown`, proved) says it of what they show.
Both hold with optimistic confirmation on or off (`Slots/TodayRunCorrect`).

## How long it takes

With `k` the lock window and `X` the gap between leaders, `todayRenews` gives

    a ≤ start of slot s₀ + (20k + 32X + 16δ_t + 5G + 51)·Δ + 1

That is `5k + 8X + 4δ_t + 13` slots after `s₀`, plus `5G/4` for the wait to sign. For `k = 2`, `X = 1`, `δ_t = 6` and
`G = 0` this is 55 slots, and `s₀` starts less than 6 slots after the GST. It is a bound for the worst case. The claims
paper reports at most 38 delays, about 10 slots, in its simulations (HR.3).

The paper level is safe from slot `a` on. Counted from the GST, with up to 4 delays until the next slot starts and 6 until
it is counted, that is `C + 20k + 32X + 16δ_t + 5G + 65` delays, where `C` is the certified catch-up. Today's heal point
is `C + 24k + 36X + 20δ_t + 5G + 56` delays after the GST, so the paper level promises safety at least 27 delays earlier (`k ≥ 2`, `X ≥ 1`, `δ_t ≥ 6`).

## How the link is made

* Nodes that run today's rules sit in between (`Combined/TodayCalls`): their runs are read off the engine (`EngineRuns`), and
  they recover once they are renewed (`TodayCallsRecovery`). The lock of `raised` may come from an earlier slot than `a`. That
  slot is not before `g`, since no block was above `H` then.
* A node that turned faulty gets nothing more in the run of nodes. So `old`, which speaks of all nodes, follows from what
  honest ones have.
* The run must be `Clean` (`layers/TODAY.md`): stock quorums and no optimistic confirmation, which is on by default.
