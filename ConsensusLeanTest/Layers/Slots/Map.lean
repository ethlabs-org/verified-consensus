module
public import ConsensusLeanTest.Layers.Slots.World

@[expose] public section

/-! # From today's situations to good slots: the statements

What each of today's situations gives the chain, as named propositions:

| Today (`Spec/Correct`) | Here | Gives |
| --- | --- | --- |
| a vote | `Joined` | who votes in a slot was awake from the start of the one before |
| a vote that a node has | `Members` | it is of a voter or of one of the others |
| `Sleepy`: `PSync 0`, the committee condition | `SleepyGood` | every slot is good |
| `Sleepy`: `PSync 0` | `SleepyReaches` | what users gave a node reaches the others |
| `Healthy`: `PSync g`, few faulty, all awake | `HealthyGood` | good slots, a catch-up after `g` |
| `Healthy`: all awake | `HealthyStays` | who is up was up for the vote after each slot before |
| `Outage`: `OutageNet`, the conditions with look-back | `OutageMapped` | an outage of the chain |
| a leader that is ready | `Proposes` | it proposes |
| an honest proposal that a node has | `OnParent` | the node has its block |

`Sends` and `Voting` are what the nodes owe for it, and `Unforged` what signatures give. Today's
condition on all validators (`SleepyOn`) is not used: the chain counts inside the committee only.
`MapProof` proves all of it. -/

namespace Consensus.Layers.Slots

open Consensus

variable {V M B : Type} [Fintype V] [DecidableEq V] (w : World V M B)

namespace World

/-- **What the nodes owe**: what honest nodes send and when, what they admit, and that none of it
is slow. -/
structure Sends : Prop where
  /-- A member that is ready 2 delays into a slot that the run reaches has sent its vote 1 delay
  into the slot, and has taken the block that it votes for when it sends it. Today it may send it
  earlier, once it has the slot's block. -/
  casts : ∀ s, w.time s 2 ≤ w.point.horizon → ∀ x ∈ w.ready s,
    ∃ m t, w.carries m s x (w.vote s x) ∧ t ≤ w.time s 1 ∧ w.log.sent x m t ∧
      w.vote s x ∈ w.taken x t
  /-- A vote that reaches a node between the start of its slot and the count is admitted, if the
  node stays awake, unless two votes of that validator are admitted already. Today a node keeps
  no third vote. -/
  admits : ∀ s d, 2 ≤ d → d ≤ 6 → ∀ v ∈ w.up s d, ∀ m x X t, w.carries m s x X →
    w.time s 0 ≤ t → t ≤ w.time s d - 1 → w.log.sent v m t ∨ w.log.recv v m t →
    (x, X) ∈ w.seen v s d ∨ x ∈ Chain.votedTwice (w.seen v s d)
  /-- What a node has admitted before `d` delays into the slot, it has sent on by then. -/
  forwards : ∀ s d, 2 ≤ d → d ≤ 5 → ∀ v ∈ w.up s d, ∀ x ∈ w.seen v s d,
    ∃ m t, w.carries m s x.1 x.2 ∧ t ≤ w.time s d ∧ w.log.sent v m t
  /-- No honest node sends a vote of a slot before the slot starts. -/
  timely : ∀ s m x X v t, w.carries m s x X → w.log.sent v m t → w.point.HonestAt v t →
    w.time s 0 ≤ t
  /-- A block that an honest node has sent on, with its chain, a node takes when it gets it, and
  has it from then on, as long as it is honest, whenever the block extends its root. A node has
  taken what it sends on. -/
  takes : ∀ u t m b v t₀, w.brings m b → w.log.sent v m t₀ → w.point.HonestAt v t₀ → t₀ ≤ t →
    w.log.sent u m t ∨ w.log.recv u m t →
    ∀ t', t ≤ t' → w.point.HonestAt u t' → b ∈ w.rooted u t' → b ∈ w.taken u t'
  /-- What an honest node has taken, it has sent on with its chain, in the moment when it took
  it, unless every honest node has it from the start, as genesis. -/
  hands : ∀ v t, w.point.HonestAt v t → ∀ b ∈ w.taken v t,
    (∀ u t', w.point.HonestAt u t' → b ∈ w.taken u t') ∨
    ∃ m t₁, w.brings m b ∧ t₁ ≤ t ∧ w.log.sent v m t₁
  /-- A proposer is honest, and at the start of the slot it sends its proposal, which brings a
  block. -/
  proposes : ∀ s, ∀ x ∈ w.proposed s,
    w.point.HonestAt x.1 (w.time s 0) ∧ w.log.sent x.1 x.2 (w.time s 0) ∧ ∃ b, w.brings x.2 b
  fastVotes : ∀ m s x X, w.carries m s x X → ¬ w.log.slow m
  fastBlocks : ∀ m b, w.brings m b → ¬ w.log.slow m
  fastProposals : ∀ s, ∀ x ∈ w.proposed s, ¬ w.log.slow x.2

/-- **Nobody speaks for an honest validator.** This is not owed by the nodes: it holds in every run
without a forged signature, because a message that carries a vote or brings a block bears the
signature of the node that sends it, and the vote the signature of its voter. -/
structure Unforged : Prop where
  /-- What an honest node sends, nobody receives before it is sent, as long as the sender is
  honest. -/
  received : ∀ m v t u t', w.Passes m → w.log.sent v m t → w.point.HonestAt v t →
    w.log.recv u m t' → w.point.HonestAt u t' → w.point.HonestAt v t' → ∃ t₀ ≤ t', w.log.sent v m t₀
  /-- Of a validator that is honest 2 delays into the slot, nodes have admitted only its vote by
  then. -/
  genuine : ∀ s x, w.point.HonestAt x (w.time s 2) → ∀ v ∈ w.up s 2, ∀ X,
    (x, X) ∈ w.seen v s 2 → X = w.vote s x

/-- **What a vote tells of its voter.** The nodes owe it too: a node votes only once it has
joined, for a block that it has, and it admits only votes of members. -/
structure Voting : Prop where
  /-- A vote of a validator that a node has admitted is the validator's vote, and the validator
  has sent it, if it is still honest. -/
  own : ∀ s d, d ≤ 6 → ∀ v ∈ w.up s d, ∀ x X, (x, X) ∈ w.seen v s d →
    w.point.HonestAt x (w.time s d) → X = w.vote s x ∧ ∃ t ≤ w.time s d, w.Votes s x t
  /-- An honest validator that has sent its vote of a slot first sent it within 1 delay of the
  slot's start, awake, with the block that it votes for, and awake since the slot before began. -/
  cast : ∀ s x t, w.Votes s x t → w.point.HonestAt x t → ∃ t' ≤ t, w.Votes s x t' ∧
    t' ≤ w.time s 1 ∧ w.point.env.awake x t' = true ∧ w.vote s x ∈ w.taken x t' ∧
    ∀ i, s ≤ i + 1 → w.point.AwakeOnClosed x (w.time i 0) t'
  /-- A node admits only votes of members of the slot's committee. -/
  member : ∀ s d, d ≤ 6 → ∀ v ∈ w.up s d, ∀ x X, (x, X) ∈ w.seen v s d → x ∈ w.committee s

/-- **Who votes in a slot was awake from the start of the one before**, until it voted
(`Chain.Run.Follows.joined`). A voter that votes 1 delay into slot `s + 1`, and not earlier, is in
`up s 5`. One that votes earlier may fall asleep right after. -/
def Joined : Prop :=
  0 ≤ w.ahead → w.Voting → ∀ s, w.time (s + 1) 2 ≤ w.point.horizon → ∀ v ∈ w.voters (s + 1),
    ∃ t ≤ w.time s 5, w.Votes (s + 1) v t ∧ w.point.HonestAt v t ∧
      w.point.AwakeOnClosed v (w.time s 0) t

/-- **Only members vote** (`Chain.Run.Follows.genuine`): a vote that a node has by the count is of
a voter of the slot or of one of the others. The look-ahead must cover the 4 delays from the read
of the voters to the count: a validator that turns faulty in between is one of the others. With a
look-back, that must cover the 2 delays from the start of the slot to the read: an honest member
that slept too long for a voter, votes, and falls asleep again is one of the others because it was
awake when it voted. -/
def Members : Prop :=
  4 * w.point.env.ΔAC ≤ w.ahead → (w.back ≤ 0 ∨ 2 * w.point.env.ΔAC ≤ w.back) → w.Sends →
    w.Voting → ∀ s, w.time s 6 ≤ w.point.horizon → ∀ d ≤ 6, ∀ v ∈ w.up s d, ∀ x X,
      (x, X) ∈ w.seen v s d → x ∈ w.voters s ∨ x ∈ w.others s

/-- **A sleepy run has only good slots**: with synchrony throughout and today's committee condition
at a threshold of a half or more, every slot that has a committee and whose votes are due before
the run ends is good. -/
def SleepyGood : Prop :=
  ∀ θ : ℚ, 1 / 2 ≤ θ → w.back ≤ 0 → 0 ≤ w.ahead → w.Sends → w.Unforged → w.Voting →
    w.log.PSync w.point 0 →
    w.point.CommitteeSleepyOn w.watched θ 0 w.catchUp w.ahead 0 w.point.horizon →
    ∀ s, w.time s 2 ≤ w.point.horizon → (w.committee s).Nonempty → w.Good s

/-- **In a sleepy run transactions reach everybody** (`Chain.Reaches`): what users gave some node
in an earlier slot, every node that is awake for the 4 delays of a slot has at the start of the
next: who counts the slot, and the next slot's proposer, who may then fall asleep. The nodes owe
nothing for it: the network passes transactions on. -/
def SleepyReaches : Prop :=
  w.log.PSync w.point 0 → ∀ s, w.time s 6 ≤ w.point.horizon → ∀ s₀ < s, ∀ v, ∀ x ∈ w.asked v s₀,
    ∀ u ∈ w.up s 4, x ∈ w.has u (s + 1)

/-- **A run that is healthy from `g` has good slots** from the first one that starts a catch-up
after `g`, if less than half of each committee is faulty. From then on every honest member votes,
since all of them are awake. -/
def HealthyGood : Prop :=
  ∀ (β βK : ℚ) (g : Time), βK ≤ 1 / 2 → w.back ≤ 0 → 0 ≤ w.ahead → 0 ≤ w.catchUp → w.Sends →
    w.Unforged → w.Voting → w.log.PSync w.point g → w.point.HealthyOn β g w.point.horizon →
    w.point.CommitteeHealthyOn w.watched βK (max g 0) w.point.horizon →
    ∀ s, max g 0 + w.catchUp + 1 ≤ w.time s 0 → w.time s 2 ≤ w.point.horizon →
      (w.committee s).Nonempty → w.Good s

/-- **In a healthy run nobody wakes up late**: from `g` on, who is awake 4 delays into a slot was
awake for the vote after each earlier slot, since all honest validators are awake. So no node has
slept through a vote after a good slot. -/
def HealthyStays : Prop :=
  ∀ (β : ℚ) (g : Time), w.point.HealthyOn β g w.point.horizon →
    ∀ i s, max g 0 ≤ w.time i 0 → i < s → w.time s 4 ≤ w.point.horizon → w.up s 4 ⊆ w.up i 5

/-- **A leader proposes.** In a slot after the first that the run reaches, a validator that is
selected to propose, and is ready when the slot starts, proposes. This is not part of `Sends`: it
is the other half of luck, and the chain needs it only to make progress. -/
def Proposes : Prop :=
  ∀ s, 0 < s → w.time s 0 ≤ w.point.horizon → ∀ p ∈ w.leader s,
    w.point.Ready w.catchUp p (w.time s 0) → ∃ m, (p, m) ∈ w.proposed s

/-- **A proposal comes with its block** (`Chain.Run.Follows.onParent`, for honest proposers): a
node that has received an honest proposal 1 delay into the slot has taken its block. This holds
whatever the network does. The world has no words for a proposal of a faulty proposer: that a node
takes such a proposal only with its block is a rule of the node, which gives its voting rule a
block only once the store has it. -/
def OnParent : Prop :=
  w.Sends → w.Unforged → ∀ s v, w.point.HonestAt v (w.time s 1 - 1) → ∀ x ∈ w.received s v,
    ∀ b, w.brings x.2 b → b ∈ w.taken v (w.time s 1 - 1)

/-- **An outage of the chain**, as far as the run reaches (`Chain.Outcome.Outage`): the slots
before `m` and from `e` on are good, slot `m` is on time, and whoever votes from `m + 1` to `e` was
awake in the `k + 1` slots up to `m`. A voter need not have counted the slot right before its
vote. -/
structure Outage (k life m e : Nat) : Prop where
  before : ∀ i < m, w.time i 2 ≤ w.point.horizon → w.Good i
  last : w.time m 2 ≤ w.point.horizon → w.OnTime m
  after : ∀ i, e ≤ i → w.time i 2 ≤ w.point.horizon → w.Good i
  short : m < e ∧ e ≤ m + life
  binds : 2 ≤ life
  stayed : ∀ s, m < s → s ≤ e → w.time s 2 ≤ w.point.horizon → ∀ v ∈ w.voters s,
    ∀ i, m ≤ i + k → i ≤ m → i + 1 < s → v ∈ w.awake i

/-- **The others are fewer than half of the committee**, in every slot that the run reaches. Locks
that are written fast or given up need it, also during an outage. -/
def FewOthers : Prop :=
  ∀ s, w.time s 2 ≤ w.point.horizon → 2 * (w.others s).card < (w.committee s).card

/-- **An outage of the network is an outage of the chain.** Slot `m` is the last whose
votes have arrived before `b₀`, and slot `e` the first whose votes are cast after `b₁`. Whoever
votes from `m + 1` to `e` was awake in the `k + 1` slots up to `m`, because the catch-up of the
outage is that long. The others are fewer than half of the committee throughout, since with a
look-back they include every member that was awake within it and does not vote. -/
def OutageMapped (k life : Nat) : Prop :=
  ∀ (θ : ℚ) (b₀ b₁ : Time), 1 / 2 ≤ θ → 0 < w.back → 0 ≤ w.ahead →
    w.Sends → w.Unforged → w.Voting → w.log.OutageNet w.point b₀ b₁ →
    (∀ δ, 0 ≤ δ → δ ≤ w.back → w.point.CommitteeSleepyOn (fun t => w.watched (max 0 (t - δ))) θ
      w.back w.catchUp w.ahead 0 w.point.horizon) →
    (∀ s, w.time s 2 ≤ w.point.horizon → (w.committee s).Nonempty) →
    ((4 * (k + life) + 2 : Nat) : Time) * w.point.env.ΔAC ≤ w.catchUp →
    ∀ m e, 2 ≤ life → m < e → e ≤ m + life → w.time m 2 ≤ b₀ → b₁ ≤ w.time e 1 →
      w.Outage k life m e ∧ w.FewOthers

end World

end Consensus.Layers.Slots
end
