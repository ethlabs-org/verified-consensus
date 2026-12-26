module
public import ConsensusLeanTest.Layers.BlankSlate.Generic.Correct
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # N1. A protocol with rounds and two-thirds quorums (after Tendermint)

A test that the generic layer is neutral. One output, final. Validators decide one block per
height, in rounds; the proposer of a round is fixed by a public rotation, and a round has no fixed
time. Definitions and claims only: the rules are a sketch of the voting, not of timeouts.

What it needed of the generic layer: `Advert.tolerance`. Safety here is "final reads agree while
less than a third is faulty"; it is not accountable (a validator can drop its lock unseen). -/

namespace Consensus.Slate.Rounds

/-- A block: its transactions. -/
abbrev Block := List Tx

/-- A vote for a block, or for none, at a height and a round. -/
structure Ballot where
  height : Nat
  round : Nat
  block : Option Block
  deriving DecidableEq

variable {V : Type} [Fintype V]

/-- What happens. Moments are numbered; several can share a time. -/
structure Run (V : Type) where
  world : World V Unit
  moments : Nat
  time : Nat → Time
  /-- The first votes (prevotes) and second votes (precommits) that a validator has cast. -/
  first : V → Nat → Set Ballot
  second : V → Nat → Set Ballot
  /-- The votes of others that a validator has received, by a moment. -/
  gotFirst : V → Nat → Set (V × Ballot)
  gotSecond : V → Nat → Set (V × Ballot)
  /-- The blocks that a validator has decided, by a moment, one per height. -/
  decided : V → Nat → List Block

/-- Two thirds of the validators are among the senders. -/
def TwoThirds (senders : Set V) : Prop := 2 * Fintype.card V ≤ 3 * senders.ncard

namespace Run

variable (r : Run V)

/-- **The rules**, for a validator while it is honest. -/
structure Follows : Prop where
  /-- One first vote and one second vote per height and round. -/
  once : ∀ v i, r.world.Honest v (r.time i) → ∀ a ∈ r.first v i, ∀ c ∈ r.first v i,
    a.height = c.height → a.round = c.round → a = c
  onceSecond : ∀ v i, r.world.Honest v (r.time i) → ∀ a ∈ r.second v i, ∀ c ∈ r.second v i,
    a.height = c.height → a.round = c.round → a = c
  /-- A second vote for a block needs two thirds of first votes for it, in its round. -/
  backed : ∀ v i, r.world.Honest v (r.time i) → ∀ a ∈ r.second v i, a.block.isSome →
    TwoThirds {u | (u, a) ∈ r.gotFirst v i}
  /-- **The lock.** After a second vote for a block, a first vote for another block at the same
  height needs two thirds of first votes for that block in a round in between. -/
  locked : ∀ v i, r.world.Honest v (r.time i) → ∀ a ∈ r.second v i, ∀ c ∈ r.first v i,
    a.height = c.height → a.round < c.round → a.block.isSome → c.block.isSome →
      a.block ≠ c.block → ∃ m, a.round < m ∧ m < c.round ∧
        TwoThirds {u | (u, ⟨c.height, m, c.block⟩) ∈ r.gotFirst v i}
  /-- A validator decides the next height with two thirds of second votes for a block. -/
  decides : ∀ v i, r.world.Honest v (r.time i) → ∀ h x, (r.decided v i)[h]? = some x →
    ∃ m, TwoThirds {u | (u, ⟨h, m, some x⟩) ∈ r.gotSecond v i}
  /-- Decisions are kept. -/
  keeps : ∀ v i j, i ≤ j → r.decided v i <+: r.decided v j
  /-- Only cast votes are received from honest validators. -/
  genuine : ∀ v i u a, r.world.Honest u (r.time i) →
    ((u, a) ∈ r.gotFirst v i → a ∈ r.first u i) ∧ ((u, a) ∈ r.gotSecond v i → a ∈ r.second u i)

/-- What users read: the transactions of the decided blocks. -/
def behaviour : Behaviour V Ledger Unit :=
  { r.world with
    moments := r.moments
    time := r.time
    read := fun _ v i => ⟨(r.decided v i).flatten⟩
    blamed := fun _ _ => ∅
    tainted := fun _ _ => ∅ }

end Run

/-- The model. -/
def model (V : Type) [Fintype V] : Model V Ledger Unit := ⟨Run V, Run.Follows, Run.behaviour⟩

/-- **What is advertised**: a final ledger. It is safe while less than a third is faulty, and live
when healthy, within `latency` delays: the rotation brings an honest proposer, so no luck is
needed. Nothing is promised about accountability (`α = 0`). -/
def advert (V : Type) (heal latency : Nat) : Advert V Unit where
  offers g := g = .final
  catchUp := 1
  watched _ _ := ∅
  α := ⟨0, 1⟩
  tolerance := some ⟨1, 3⟩
  sleepy := none
  outage := none
  healthy := some
    { β := ⟨1, 3⟩, βWatched := ⟨1, 3⟩, slow := 1, chance := fun _ _ _ _ => True,
      heal := fun _ => heal, latency := fun _ => latency }

/-- **The claim.** -/
def Claim (V : Type) [Fintype V] (heal latency : Nat) : Prop :=
  Correct (model V) (advert V heal latency)

end Consensus.Slate.Rounds

end
