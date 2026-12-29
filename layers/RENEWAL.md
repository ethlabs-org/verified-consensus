# Where the renewal comes from

`Combined/TodayRecovery` proves that the chain recovers once it is *renewed*. `Combined/TodayReset` says that a healthy run
is renewed in time, with `Optimistic/Reset` for early confirmation and `Combined/TodayEpbsReset` for ePBS. `Slots/TodayRunRenews`
and `Slots/EpbsRunRenews` prove that a healthy run of today's engines meets the premises, so it recovers in time
(`EngineRecovers`). This holds for any quorum rule (`Today.BackedRenewsInTime`, `Optimistic.BackedRenewsInTime`,
`TodayEpbsQuick.BackedRenewsInTime`), so also while the validator set changes. Nothing here uses today's own proof that a healthy
run is renewed.

There is one proof (`Check/ResetQuick`, `Setting.renews`), for any way to find a head. ePBS is one way (`Check/EpbsReset`).
Without early confirmation the level is the one in which nobody confirms early (`Check/ResetOff`).

## The conditions of `Renewed`, and what gives them today

| Condition | Source today | Status |
| --- | --- | --- |
| `good`: good slots since `g` | `Spec/Correct.Healthy`, by `Slots/Map.HealthyGood` | proved for a world with slots |
| `stayed`: who is awake was awake for all votes since `g` | `Healthy`, by `Slots/Map.HealthyStays` | proved for a world with slots, for nodes awake until the count |
| `old` | `reached`: `H` is the greatest height of a block that a node has in slot `s₀` | proved for today's runs |
| `raised` | `Today.BackedRenewsInTime`, `Optimistic.BackedRenewsInTime`, `TodayEpbsQuick.BackedRenewsInTime` | proved on paper, premises proved for today's runs |
| votes only below a lock or the root (`Tied.signed`) | part of `Runs` | proved for all runs of today without a hash collision |
| fewer than a third offended | `Healthy` at `β = 1/3` | proved for today's runs (`fewOffend`) |

In today's library `H` is `H_z` (`Healing.Growing.HZ`), and `raised` is the lock with which the first honest validator signs a
vote for height `H_z + 1` (`Healing.Growing.IsReset`).

**No lock from before slot `g` matters.** A node finds only a block that it has. So a lock above `H` rests on slots from
`g` on, and an honest vote above `H` was signed for such a lock. How long old locks last plays no part, and the chain is
safe from slot `a` on.

**Nobody sleeps until the chain is renewed.** `stayed` is about all awake nodes. A node that slept while the block of
`raised` got its lock may still hold a lock against it, and would then output nothing. In a healthy run every honest
validator is awake from the GST on, so an honest node that is awake in slot `a` was awake in all good slots before.

**Later nodes may sleep.** A node that was awake until slot `a` has given up its older locks against the block of `raised`,
and every lock written later is on one chain with it. So `stayed` asks nothing about slots after `a`. For the engine this is
`Service` (`Slots/Service`): everybody honest is awake until some time that is not before the heal point, and afterwards the
ready members of every committee outnumber the faulty ones. So a run that heals and then hands over to a sleepy phase keeps
its guarantees (`goldilocksContinues` in `Slots/TodayRunContinues`, `epbsContinues` in `Slots/EpbsContinues`).

Only the votes matter here. A node may vote and then sleep through the count: it has moved its locks with the vote, and
without a count it writes no new ones. So `stayed` asks only that who is awake 4 delays into a slot, when it may propose,
was awake for the vote after each earlier good slot. A node that sleeps earlier may still have signed for finality, and
`Tied.signed` covers that.

## What users get from it

`EngineLive` (`Slots/TodayRunRecoveryLive`, proved): after recovery, what users gave to awake honest nodes by the start of
slot `s` is on the chain of a block that every awake node confirms from the count of slot `s + X` on, so within `4X + 10`
delays. This is about what nodes confirm. `EngineShownLive` (`Slots/TodayRunShown`, proved) says it of what they show.
Both hold with optimistic confirmation on or off (`Slots/TodayRunCorrect`).

## How long it takes

With `k` the lock window, `X` the gap between leaders and `δ_t` the finality timeout, the chain is renewed at most
`5k + 8X + 4δ_t + 8` slots after `s₀` (`resetSlots`), in either protocol. The wait of a validator for its turn to sign adds
nothing: a timeout pays for it. For `k = 2`, `X = 1` and `δ_t = 6` this is 50 slots, and `s₀` starts less than 6 slots after
the GST. It is a bound for the worst case. The claims paper reports at most 38 delays, about 10 slots, in its simulations
(HR.3).

Counted from the GST, with up to 24 delays until slot `s₀` starts and 6 until the renewed slot is counted, that is
`20k + 32X + 16δ_t + 62` delays. Today's heal point is `40k + 44X + 28δ_t + 5G + 75` delays after the GST, with `G` the
longest wait for a turn to sign. So the paper level promises safety at least 137 delays earlier (`k ≥ 2`, `X ≥ 1`,
`δ_t ≥ 6`).

## How the link is made

* Nodes that run today's rules sit in between (`Combined/TodayCalls`): their runs are read off the engine (`EngineRuns`), and
  they recover once they are renewed (`TodayCallsRecovery`). A lock that a node holds on paper is one that it holds
  (`node_holds_off`, `node_holds_on`).
* A node that turned faulty gets nothing more in the run of nodes. So `old`, which speaks of all nodes, follows from what
  honest ones have.
* The run must be `Faithful` (`layers/TODAY.md`), and its quorums must be as in `Counted` or `Quorate`. For a fixed set both follow
  from the bound on the faulty.
