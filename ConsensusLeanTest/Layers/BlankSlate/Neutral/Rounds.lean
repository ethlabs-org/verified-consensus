module
public import ConsensusLeanTest.Layers.BlankSlate.Generic.Correct
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # N1. A protocol with rounds and two-thirds quorums (after Tendermint)

A test that the generic layer is neutral. One output, final. Validators decide one block per
height, in rounds; the proposer of a round is fixed by a public rotation, and a round has no fixed
time. So the statement knows no slot and no proposer: `chance` is `True`, nothing is watched, and
there is no luck.

What it needed of the generic layer: `Advert.tolerance`. Safety here is "final reads agree while
fewer than a third are faulty"; it is not accountable (a validator can drop its lock unseen).

**Left out, so the claim is false as stated.** The rules say when a validator may vote and decide,
never that it must: proposals, timeouts and the duty to vote are missing, and a run in which nothing
happens follows the rules. What a block may hold is not restricted either. The file tests the shape
of the statement, not the protocol. -/

namespace Consensus.Slate.Rounds

open Consensus

/-- A block: its transactions. -/
abbrev Block := List Tx

/-- A vote for a block, or for none, at a height and a round. -/
structure Ballot where
  height : Nat
  round : Nat
  block : Option Block
  deriving DecidableEq

variable {V : Type} [Fintype V]

/-- What happens. -/
structure Run (V : Type) where
  world : World V Unit
  cuts : Nat
  time : Nat → Time
  /-- The first votes (prevotes) and second votes (precommits) that a validator has cast. -/
  first : V → Nat → Set Ballot
  second : V → Nat → Set Ballot
  /-- The votes of others that a validator has received, by a cut. -/
  gotFirst : V → Nat → Set (V × Ballot)
  gotSecond : V → Nat → Set (V × Ballot)
  /-- The blocks that a validator has decided, by a cut, one per height. -/
  decided : V → Nat → List Block

/-- Two thirds of the validators are among the senders. -/
def TwoThirds (senders : Set V) : Prop := 2 * Fintype.card V ≤ 3 * senders.ncard

namespace Run

variable (r : Run V)

/-- Honest at a cut. -/
def Honest (v : V) (i : Nat) : Prop := r.world.point.HonestAt v (r.time i)

/-- **The rules**, for a validator while it is honest. -/
structure Follows : Prop where
  /-- One first vote and one second vote per height and round. -/
  once : ∀ v i, r.Honest v i → ∀ a ∈ r.first v i, ∀ c ∈ r.first v i,
    a.height = c.height → a.round = c.round → a = c
  onceSecond : ∀ v i, r.Honest v i → ∀ a ∈ r.second v i, ∀ c ∈ r.second v i,
    a.height = c.height → a.round = c.round → a = c
  /-- A second vote for a block needs two thirds of first votes for it, in its round. -/
  backed : ∀ v i, r.Honest v i → ∀ a ∈ r.second v i, a.block.isSome →
    TwoThirds {u | (u, a) ∈ r.gotFirst v i}
  /-- **The lock.** After a second vote for a block, a first vote for another block at the same
  height needs two thirds of first votes for that block in a round in between. -/
  locked : ∀ v i, r.Honest v i → ∀ a ∈ r.second v i, ∀ c ∈ r.first v i,
    a.height = c.height → a.round < c.round → a.block.isSome → c.block.isSome →
      a.block ≠ c.block → ∃ m, a.round < m ∧ m < c.round ∧
        TwoThirds {u | (u, ⟨c.height, m, c.block⟩) ∈ r.gotFirst v i}
  /-- A validator decides a height with two thirds of second votes for a block. -/
  decides : ∀ v i, r.Honest v i → ∀ h x, (r.decided v i)[h]? = some x →
    ∃ m, TwoThirds {u | (u, ⟨h, m, some x⟩) ∈ r.gotSecond v i}
  /-- Decisions are kept. -/
  keeps : ∀ v i j, i ≤ j → r.decided v i <+: r.decided v j
  /-- Only cast votes are received from honest validators. -/
  genuine : ∀ v i u a, r.Honest u i →
    ((u, a) ∈ r.gotFirst v i → a ∈ r.first u i) ∧ ((u, a) ∈ r.gotSecond v i → a ∈ r.second u i)

/-- What users read: the transactions of the decided blocks, as the final output. No evidence. -/
def behaviour : Behaviour V Tx Unit :=
  { r.world with
    cuts := r.cuts
    cutTime := r.time
    read := fun c => if c = .final then some fun v i => (r.decided v i).flatten else none
    Item := Empty
    view := fun _ _ => ∅
    convicts := fun _ _ => False
    signer := fun _ => none
    lists := fun _ => []
    forged := fun _ _ => False
    collision := False }

end Run

/-- The model. -/
def model (V : Type) [Fintype V] : Model V Tx Unit := ⟨Run V, Run.Follows, Run.behaviour⟩

/-- **What is advertised**: a final ledger. It is safe while fewer than a third are faulty, and live
when healthy, within `latency` delays: the rotation brings an honest proposer, so no luck is
needed. Nothing is promised about accountability (`α = 0`), sleepy times or outages. -/
def advert (V : Type) [Fintype V] (heal latency : Nat) : Advert V Unit where
  Idx := Unit
  idx := ⟨()⟩
  catchUp := 1
  watched _ _ := Finset.univ
  α := 0
  tolerance := some (1 / 3)
  sleepy := none
  outage := none
  healthy := some
    { β := 1 / 3, βWatched := 1, slow := 1, chance := fun _ _ _ _ _ => True,
      heal := fun _ _ => heal, latency := fun _ _ => latency }

/-- **The claim.** -/
def Claim (V : Type) [Fintype V] [DecidableEq V] (heal latency : Nat) : Prop :=
  Correct (model V) (advert V heal latency)

end Consensus.Slate.Rounds

end
