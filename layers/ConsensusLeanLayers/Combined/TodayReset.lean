module
public import ConsensusLeanLayers.Combined.TodayBacked

@[expose] public section

/-! # A healthy run is renewed in time: the statement

`Combined/TodayRecovery` and `Combined/TodayFinality` start from a chain that is *renewed*: some
node holds a lock on a block above every height that nodes had when the good slots began. This file
says that a healthy run gets there, and within which time. A healthy run of today's engines meets
the premises (`Slots/TodayRunRenews`, `Slots/EpbsRunRenews`). In today's
library it is `Generic.exists_reset_within`.

**Why it happens.** While nobody holds a lock above `H`, honest validators vote to leave heights up
to `H` only, so no chain is above height `H + 1`. A head stops at the greatest height that a node
knows or one behind. Call the greatest height and the pair justified right below it, if any, the
*frame* of a node. A frame only moves up, and while nobody is locked above `H` it has four values,
in one order. So of four stretches in a row, the frame stays in one. There the block of a sole
leader gets every vote. A timeout later the next leader has the votes of all honest validators for
this height on his chain, and his block is one height up. After 2, 1, 1 or 0 such rounds, by the
kind of frame, a leader's block is above `H`, and the count of its slot locks it.

**The root is not part of the frame.** A node's root can climb while its frame stays, more than
three times. The proof must not use equal limits. It uses that every root lies below a block of the
greatest height or one behind (`Check/ResetFrames.Passing.root_below`, from `Record.Binds` and
`Settling.finalized`).

**The numbers.** Each is a sum of the named costs below, so a change of a wait is one definition
and the lemma that uses it. A round is a timeout and the wait for the next leader. The timeout
pays for the count, the turn and the way of a vote (`6 + wait + way ≤ 4 * timeout`), so a stretch
ends with 2 slots for the last count and no more. A validator's turn also ends one hop before the
next leader proposes (`8 + wait ≤ 4 * timeout`), so that the frame holds for what it knows when it
signs. The conditions reach to the count of the last slot (`4 * n + 6 ≤ z`): only there is somebody
known to be up. A lock lasts at least 2 slots (`2 ≤ k`, `2 ≤ c`): a new fast lock is kept only if
it still binds two slots after the one that it was written for, so with less no lock would renew
the chain. The renewal is not before slot `g`.

| Here | In today's library |
| --- | --- |
| `Before.old` | `ResetBound.held`: a node honest at the cut had at most `h` there |
| `Settling.reached` | `ResetBound.attained` and the relay: `HZ_le_hmax_at_from` |
| follows from `old` and `SignedByRules.only` | `ResetBound.rows`: late rows above `h` |
| `Renewed.raised`, the conclusion | `IsReset`: an honest validator signs above `HZ` |
| the frame | `FrameWindow`: `hmax`, the top status and `J` |
| `Settling.pairs` | `ProtocolBlocks.jMax_of_reachable` |
| `settleSlots` | `ACHealing.warmup`, which is `k` |
| `roundSlots` | `δt + Gp - 1` in Goldilocks, `timeout + X` in ePBS |
| `resetSlots` | four windows, with `riseRounds` 2, 1, 1 and 0 |

The same claim is stated for early confirmation (`Optimistic/Reset`) and for ePBS
(`Combined/TodayEpbsReset`), with `Settling` and the numbers of this file. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## What is asked beyond `Growing` -/

/-- **A node goes by the newest pair** that a chain it knows has justified at or above its root:
the one of the greatest height, and among pairs of one height the one whose block has the greatest
`rank`. This is what `TodayCalls.learn` does. `Tied.pair` leaves open which pair a node takes. -/
def NewestPair (justified : B → Option (Nat × B)) (rank : B → Nat) (N : Known B) : Prop :=
  ∀ b ∈ N.chains, ∀ p, justified b = some p → N.root ≤ p.2 →
    ∃ q, N.justified = some q ∧ (p.1 < q.1 ∨ p.1 = q.1 ∧ rank p.2 ≤ rank q.2)

/-- **A healthy stretch after a disturbance**, from slot `g` to slot `n`, with a leader at least
every `X` slots. It is a condition of the healthy run, next to `Growing`. -/
structure Settling (rank : B → Nat) (locks : SignerLocks V B) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : (time : Nat) → Set V)
    (e : FinalityRun V B) (o : Outcome V B) (g H X n : Nat) : Prop
    extends Before r f o g H (fun i => n < i) where
  /-- **Every awake node has a block of height `H` or more**, when the votes of the next slot have
  arrived. Without this `H` is only a bound, and the chain may have further to climb than two
  rounds.

  It is not enough that *some* node had such a block. The node may have turned faulty before the
  network settled, and the level has no rule that passes on what a node had that is not up
  (`Run.Good.relay` asks the giver to be up). The engines have one: a block is passed on when it is
  taken, so what a node had while it was honest reaches all (`HZ_le_hmax_at_from` in Goldilocks,
  `ResetBound.attained` with the relay in ePBS). So `H` is the greatest height that a node had while
  it was honest, by the cut: `HZ` and `heldHeight`.

  A block that turns up later, from a faulty node or one that slept, is not above `H + 1`: a chain
  leaves height `H + 1` only with an honest vote for it, and that vote is the renewal. So a late
  release moves the frame, at most three times, and is paid for by the four stretches. -/
  reached : ∀ v ∈ r.up (g + 1) 2, ∃ b ∈ r.has v (4 * (g + 1) + 2), H ≤ f.height b
  /-- **Nodes go by the newest pair**, when they act and when they sign. To be proved from `learn`
  for nodes with calls, as `Check/TodayCallsNewest` proves `Growing.newest`. -/
  pairs : ∀ v t, NewestPair justified rank (K v t) ∧ NewestPair justified rank (e.knows v t)
  /-- **A validator signs for a block on which it holds a lock then**, or did up to two delays
  before, or for one at or below its root. An engine can sign at a time before it counts at the same
  time, and then goes by the locks of the moment before. And an engine's lock whose last slot is `s`
  still counts 3 delays into slot `s + 1`, while the level holds it until 1 delay into that slot and
  drops it at the count. `SignedByRules.only` says less: that it holds *or
  held* a lock on the block that its vote names. An old lock can be on another chain, and a round
  needs that the block for which a validator signs at its turn is not above what the next leader
  builds on. Goldilocks has this for every such call (`AC.toFG_source_below_lock_or_finalized`). -/
  recent : ∀ t, ∀ u ∈ honest t, ∀ X, e.source u t = some X →
    (∃ t', t' ≤ t ∧ t ≤ t' + 2 ∧ locks.holds u t' X) ∨ X ≤ (K u (t + 1)).root
  /-- **No two blocks are justified at one height** on chains that nodes know until the stretch
  ends. A node's choice by rank does not give this, and `Offends` does not count two such votes.
  The links prove it from the bounds of the healthy situation (`CertsAgree.justified` in today's
  library, for any quorum rule). -/
  agree : ∀ v t v' t', t ≤ 4 * n + 6 → t' ≤ 4 * n + 6 → ∀ b ∈ r.has v t, ∀ b' ∈ r.has v' t',
    ∀ h J J', justified b = some (h, J) → justified b' = some (h, J') → J = J'
  /-- **A chain finalizes only what it has justified.** `Record.Rules.finalize` asks votes only,
  and `Moves.step` leaves open which block a chain finalizes. Without this a chain of the greatest
  height could finalize a block right below it that no chain justified. That turns a root against a
  leader's block of this height and leaves the frame as it is, so no number of stretches would pay
  for it. The engines finalize a pending pair only, and a pending pair was justified on the chain
  (`pending_justified` in today's library). -/
  finalized : ∀ v t, t ≤ 4 * n + 6 → ∀ b ∈ r.has v t, ∀ p, f.final b = some p →
    ∃ a ≤ b, justified a = some p
  /-- **A leader's block is above the height that the leader knows as justified.** The leader has
  the votes that justified the pair, since it knows a chain with them, and it puts them on its own
  chain. So its block leaves the height of the pair even if its head had not. With this a stretch
  whose frame has a justified pair needs one round less: the rounds are 2, 1, 1 and 0. Without it
  they are 2, 2, 1 and 1, which is `2 (timeout + X)` slots more than today's bound allows. Today's
  library: the second half of `proposal_height` (Goldilocks) and `own_proposal_height` (ePBS). -/
  lifts : ∀ s, g ≤ s → s ≤ n → ∀ p Q, (p, Q) ∈ r.leaders (s + 1) → ∀ h J,
    (K p (4 * (s + 1))).justified = some (h, J) → h < f.height Q.block
  /-- **Who is up 4 delays into a slot was up for the count of the slot before.** `Before.stayed`
  says so for the vote only, 5 delays into the slot, because after an outage a node may miss a
  count. In a healthy run nobody honest sleeps, so the links prove this as they prove `stayed`. It
  is needed for proposers and voters: what they go by when they act is what they had at the count,
  and that is where the frame is read. After slot `n` a node may sleep. -/
  counted : ∀ i, g ≤ i → i < n → ∀ v ∈ r.up (i + 1) 4, v ∈ r.up i 6
  /-- Every `X` slots in a row have one with a sole honest leader. -/
  led : ∀ s, g ≤ s → s + X ≤ n + 1 → ∃ i, s ≤ i ∧ i < s + X ∧ ∃ p Q, o.onlyLeader i p Q

/-! ## The time, as a sum of named costs -/

/-- Slots after which no lock binds that was written before: a lock lasts `k` slots. It is paid
once after slot `g`, so that the `k` slots behind every new slow lock are good ones, and once in
each stretch, so that every lock was written while the frame stayed. A new slow lock needs no second
wait: it is compared with an older lock through what was found in the older lock's slot, and what
is found in one good slot is on one chain (`Check/QuickRound.Turn.found_found`). -/
def settleSlots (k : Nat) : Nat := k

/-- Slots of one round: the timeout of the height, and the wait for the next leader. -/
def roundSlots (timeout X : Nat) : Nat := timeout + X

/-- Slots of a stretch in which the frame stays: settle, wait for a leader, the rounds, and 2 for
the count of the last leader's slot. -/
def stretchSlots (k X timeout rounds : Nat) : Nat :=
  settleSlots k + X + rounds * roundSlots timeout X + 2

/-- **The slots of the reset**: one settling after slot `g`, then four stretches, of which the frame
stays in one. A leader's block is 2, 1, 1 or 0 heights short of `H + 1`, by the kind of frame. In
all `5 k + 8 X + 4 timeout + 8` slots. -/
def resetSlots (k X timeout : Nat) : Nat :=
  settleSlots k + (stretchSlots k X timeout 2 + stretchSlots k X timeout 1 +
    stretchSlots k X timeout 1 + stretchSlots k X timeout 0)

theorem resetSlots_eq (k X timeout : Nat) :
    resetSlots k X timeout = 5 * k + 8 * X + 4 * timeout + 8 := by
  simp only [resetSlots, stretchSlots, settleSlots, roundSlots]
  omega

/-! ## The claim -/

/-- **What a chain finalized, it justified first.** So a lock on the block, or a root above it, is
two steps older than the chain: one step for the votes that justified it, and one for those that
finalized it (`Optimistic.BackedTimed.finalized`). -/
def LockedFirst (P : Parts V B) (r : Run V B) (f : Record V B) (K : V → Nat → Known B) : Prop :=
  ∀ v t, ∀ b ∈ r.has v t, ∀ p, f.final b = some p →
    ∃ t' < t, ∃ t'' < t', ∃ w, P.locked r w t'' p.2 ∨ p.2 ≤ (K w t'').root

/-- **A healthy run is renewed in time, for any quorum rule.** From slot `g` on let the slots be
good, with the conditions of `BackedGrowing` and `Settling`, and let a timeout pay for the count,
the turn and the way of a vote. Then within `resetSlots` slots some node holds a lock on a block
above height `H`: the chain is `Renewed`. Who is honest can change with time.

**Five premises are there because of the proof.** It takes this level for the case of
`Optimistic/Reset` in which nobody confirms early, and that claim asks them of every run:
* no committee is empty;
* the others are fewer than half of each committee from slot `g` on;
* a proposal is directly on its parent, with no block between the two;
* where a block is finalized, no chain decided on another block of its height (`Sole`);
* what a chain finalized was locked two steps before (`LockedFirst`).

A healthy run of today's engine meets all of them, for any quorum rule
(`Slots/TodayRunRenews.meets_off`). -/
def BackedRenewsInTime (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : (time : Nat) → Set V)
    (e : FinalityRun V B) (enough tested : B → Set V → Prop) (g H z X : Nat),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
      let o := r.outcome P
      let n := g + resetSlots k X e.timeout
      BackedRuns k c committee rank r f justified K enough → (∀ s, (committee s).Nonempty) →
        FewOthers committee r g → (∀ s v, ∀ Q ∈ r.received s v, Q.parent ⋖ Q.block) →
        f.Sole justified enough → LockedFirst P r f K →
        BackedGrowing committee (signerLocks k c committee rank f K r) r f justified K honest e
          enough tested g z →
          Settling rank (signerLocks k c committee rank f K r) r f justified K honest e o g H X
              n →
            o.GoodFrom g n → 4 * n + 6 ≤ z →
            1 ≤ X → 6 + e.wait + e.way ≤ 4 * e.timeout → 8 + e.wait ≤ 4 * e.timeout →
            2 ≤ k → 2 ≤ c → ∃ a, g ≤ a ∧ a ≤ n ∧ Renewed f P r g H a

/-- **A healthy run is renewed in time**, with a fixed set of validators of which two thirds are
honest. It is one case of `BackedRenewsInTime`, with the same premises. `Sole` follows here from few
offenders. -/
def RenewsInTime (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V)
    (e : FinalityRun V B) (g H z X : Nat),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
      let o := r.outcome P
      let n := g + resetSlots k X e.timeout
      Runs k c committee rank r f justified K honest → (∀ s, (committee s).Nonempty) →
        FewOthers committee r g → (∀ s v, ∀ Q ∈ r.received s v, Q.parent ⋖ Q.block) →
        LockedFirst P r f K →
        Growing committee (signerLocks k c committee rank f K r) r f justified K honest e g z →
          Settling rank (signerLocks k c committee rank f K r) r f justified K (fun _ => honest) e
              o g H X n →
            o.GoodFrom g n → 4 * n + 6 ≤ z →
            1 ≤ X → 6 + e.wait + e.way ≤ 4 * e.timeout → 8 + e.wait ≤ 4 * e.timeout →
            2 ≤ k → 2 ≤ c → ∃ a, g ≤ a ∧ a ≤ n ∧ Renewed f P r g H a

/-- **This happens after real trouble**: a run meets `Growing` and `Settling` together, with good
slots. When they begin nobody holds a lock above `H`, which is not genesis' height. Later a block of
height `H + 1` turns up at a node that had none, while still nobody holds a lock above `H`: a late
release, which moves the frame. -/
def ResetHappens : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V)
  (e : FinalityRun V B) (g H X : Nat),
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
    let o := r.outcome P
    let n := g + resetSlots k X e.timeout
    2 ≤ k ∧ 2 ≤ c ∧ 1 ≤ X ∧ 1 ≤ H ∧ 1 ≤ e.way ∧ 6 + e.wait + e.way ≤ 4 * e.timeout ∧
      8 + e.wait ≤ 4 * e.timeout ∧
      Runs k c committee rank r f justified K honest ∧ (∀ s, (committee s).Nonempty) ∧
        FewOthers committee r g ∧ (∀ s v, ∀ Q ∈ r.received s v, Q.parent ⋖ Q.block) ∧
        LockedFirst P r f K ∧
        (∀ z, Growing committee (signerLocks k c committee rank f K r) r f justified K honest e g
          z) ∧
        Settling rank (signerLocks k c committee rank f K r) r f justified K (fun _ => honest) e o
          g H X n ∧
          o.GoodFrom g n ∧
          (∀ v, ∀ Y ∈ P.holds r v g, f.height Y ≤ H) ∧
            ∃ s v b, g + 1 < s ∧ s ≤ n ∧ b ∈ r.has v (4 * s + 2) ∧ f.height b = H + 1 ∧
              (∀ c ∈ r.has v (4 * s), f.height c ≤ H) ∧ ∀ w, ∀ Y ∈ P.holds r w s, f.height Y ≤ H

end Consensus.Layers.Today
end
