module
public import ConsensusLeanTest.Layers.Slots.World

@[expose] public section

/-! # From today's situations to good slots: the statements

What each of today's situations gives the chain, as named propositions:

| Today (`Spec/Correct`) | Here | Gives |
| --- | --- | --- |
| a long enough catch-up | `Joined` | who votes in a slot was awake in the one before |
| `Sleepy`: `PSync 0`, the committee condition | `SleepyGood` | every slot is good |
| `Sleepy`: `PSync 0` | `SleepyReaches` | what users gave a node reaches the others |
| `Healthy`: `PSync g`, few faulty, all awake | `HealthyGood` | good slots, a catch-up after `g` |
| `Outage`: `OutageNet`, the conditions with look-back | `OutageMapped` | an outage of the chain |

`Sends` is what the nodes owe for it. Today's condition on all validators (`SleepyOn`) is not used:
the chain counts inside the committee only. `MapProof` proves `Joined`, `SleepyGood` and
`SleepyReaches`. -/

namespace Consensus.Layers.Slots

open Consensus

variable {V M B : Type} [Fintype V] [DecidableEq V] (w : World V M B)

namespace World

/-- **What the nodes owe**: when honest nodes send, and that none of it is slow. -/
structure Sends : Prop where
  /-- A voter sends its vote 1 delay into the slot. -/
  casts : ∀ s, ∀ x ∈ w.voters s, w.log.sent x (w.ballot s x (w.vote s x)) (w.time s 1)
  /-- Nodes pass on votes: what an awake node has before `d` delays into the slot, it has sent by
  then, or two other votes of the same sender. Today a node keeps no third vote. -/
  forwards : ∀ s, ∀ v ∈ w.awake s, ∀ d, 2 ≤ d → d ≤ 5 →
    Chain.Backed (w.seen v s d) {x | ∃ t ≤ w.time s d, w.log.sent v (w.ballot s x.1 x.2) t}
  /-- A proposer is honest and sends its proposal at the start of the slot. -/
  proposes : ∀ s, ∀ x ∈ w.proposed s,
    w.point.HonestAt x.1 (w.time s 0) ∧ w.log.sent x.1 x.2 (w.time s 0)
  fastVotes : ∀ s x X, ¬ w.log.slow (w.ballot s x X)
  fastProposals : ∀ s, ∀ x ∈ w.proposed s, ¬ w.log.slow x.2

/-- **Who votes in a slot was awake in the one before**, if the catch-up covers the 6 delays from
the start of a slot to its count. -/
def Joined : Prop :=
  0 ≤ w.ahead → 6 * w.point.env.ΔAC ≤ w.catchUp → ∀ s, w.time s 6 ≤ w.point.horizon →
    ∀ v ∈ w.voters (s + 1), v ∈ w.awake s

/-- **A sleepy run has only good slots**: with synchrony throughout and today's committee condition
at a threshold of a half or more, every slot that the run reaches and that has a committee is
good. -/
def SleepyGood : Prop :=
  ∀ θ : ℚ, 1 / 2 ≤ θ → w.back ≤ 0 → 0 ≤ w.ahead → w.Sends → w.log.PSync w.point 0 →
    w.point.CommitteeSleepyOn w.watched θ 0 w.catchUp w.ahead 0 w.point.horizon →
    ∀ s, w.time s 6 ≤ w.point.horizon → (w.committee s).Nonempty → w.Good s

/-- **In a sleepy run transactions reach everybody** (`Chain.Reaches`): what users gave some node
in an earlier slot, every node that is awake in a slot has at the start of the next. The nodes owe
nothing for it: the network passes transactions on. -/
def SleepyReaches : Prop :=
  w.log.PSync w.point 0 → ∀ s, w.time s 6 ≤ w.point.horizon → ∀ s₀ < s, ∀ v, ∀ x ∈ w.asked v s₀,
    ∀ u ∈ w.awake s, x ∈ w.has u (s + 1)

/-- **A run that is healthy from `g` has good slots** from the first one that starts a catch-up
after `g`, if less than half of each committee is faulty. -/
def HealthyGood : Prop :=
  ∀ (β βK : ℚ) (g : Time), βK ≤ 1 / 2 → w.back ≤ 0 → 0 ≤ w.ahead → w.Sends →
    w.log.PSync w.point g → w.point.HealthyOn β g w.point.horizon →
    w.point.CommitteeHealthyOn w.watched βK (max g 0) w.point.horizon →
    ∀ s, max g 0 + w.catchUp + 1 ≤ w.time s 0 → w.time s 6 ≤ w.point.horizon →
      (w.committee s).Nonempty → w.Good s

/-- **An outage of the chain**, as far as the run reaches (`Chain.Outcome.Outage`): the slots
before `m` and from `e` on are good, slot `m` is on time, and whoever votes from `m + 1` to `e` was
awake in the `k + 1` slots up to `m`. -/
structure Outage (k life m e : Nat) : Prop where
  before : ∀ i < m, w.time i 6 ≤ w.point.horizon → w.Good i
  last : w.time m 6 ≤ w.point.horizon → w.OnTime m
  after : ∀ i, e ≤ i → w.time i 6 ≤ w.point.horizon → w.Good i
  short : m < e ∧ e ≤ m + life
  binds : 2 ≤ life
  stayed : ∀ s, m < s → s ≤ e → w.time s 2 ≤ w.point.horizon → ∀ v ∈ w.voters s,
    ∀ i, m ≤ i + k → i ≤ m → v ∈ w.awake i

/-- **An outage of the network is an outage of the chain.** Slot `m` is the last whose
votes have arrived before `b₀`, and slot `e` the first whose votes are cast after `b₁`. Whoever
votes from `m + 1` to `e` was awake in the `k + 1` slots up to `m`, because the catch-up of the
outage is that long. -/
def OutageMapped (k life : Nat) : Prop :=
  ∀ (θ : ℚ) (b₀ b₁ : Time), 1 / 2 ≤ θ → 0 < w.back → 0 ≤ w.ahead →
    w.Sends → w.log.OutageNet w.point b₀ b₁ →
    (∀ δ, 0 ≤ δ → δ ≤ w.back → w.point.CommitteeSleepyOn (fun t => w.watched (max 0 (t - δ))) θ
      w.back w.catchUp w.ahead 0 w.point.horizon) →
    (∀ s, w.time s 6 ≤ w.point.horizon → (w.committee s).Nonempty) →
    ((4 * (k + life) + 2 : Nat) : Time) * w.point.env.ΔAC ≤ w.catchUp →
    ∀ m e, 2 ≤ life → m < e → e ≤ m + life → w.time m 2 ≤ b₀ → b₁ ≤ w.time e 1 → w.Outage k life m e

end World

end Consensus.Layers.Slots
end
