module
public import ConsensusLeanTest.Layers.BlankSlate.Generic.Correct
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # N2. A longest-chain protocol

A test that the generic layer is neutral. One output, available. In each slot a lottery makes zero,
one or several validators proposers; a proposer extends a longest chain that it knows; a block is
read once `depth` blocks are on top of it. The lottery is the luck of the run.

What it needed of the generic layer: `SleepyAd.fair`. Safety here assumes something of the lottery,
which the regimes could not say.

**Left out, so the claim is false as stated.** A block may hold any transactions, repeated or never
submitted, so `AlwaysTx` fails. And `Fair` is too weak a condition on the lottery: a faulty proposer
can extend two chains in one slot, which it does not count. The file tests the shape of the
statement, not the protocol. -/

namespace Consensus.Slate.LongestChain

open Consensus

/-- A block: its slot, its proposer and its transactions. A chain lists its blocks, oldest first. -/
structure Block (V : Type) where
  slot : Nat
  by_ : V
  txs : List Tx

variable {V : Type}

/-- The luck: who may propose in each slot. -/
abbrev Lottery (V : Type) := Nat → Set V

/-- What happens. Slot `s` is the time of `s` message delays. -/
structure Run (V : Type) where
  world : World V (Lottery V)
  slots : Nat
  /-- The chains that a validator knows at the end of a slot. -/
  knows : V → Nat → Set (List (Block V))
  /-- The chain that it has adopted then. -/
  chain : V → Nat → List (Block V)

/-- Honest and awake in a slot. -/
def Up (w : World V (Lottery V)) (v : V) (s : Nat) : Prop :=
  w.point.HonestAt v (w.delays s) ∧ w.point.env.awake v (w.delays s) = true

namespace Run

variable (r : Run V) (depth : Nat)

/-- A chain that the lottery allows: slots increase, and each block is by a proposer of its slot. -/
def Allowed (c : List (Block V)) : Prop :=
  c.Pairwise (fun a e => a.slot < e.slot) ∧ ∀ a ∈ c, a.by_ ∈ r.world.luck a.slot

/-- **The rules.** -/
structure Follows : Prop where
  /-- Only allowed chains are known, and none from the future. -/
  allowed : ∀ v s, ∀ c ∈ r.knows v s, r.Allowed c ∧ ∀ a ∈ c, a.slot ≤ s
  /-- Nothing is forgotten. -/
  keeps : ∀ v s, r.knows v s ⊆ r.knows v (s + 1)
  /-- The adopted chain is a longest known one. -/
  longest : ∀ v s, r.chain v s ∈ r.knows v s ∧ ∀ c ∈ r.knows v s, c.length ≤ (r.chain v s).length
  /-- A proposer that is honest and awake adds one block to the chain it had adopted. -/
  proposes : ∀ v s, Up r.world v (s + 1) → v ∈ r.world.luck (s + 1) →
    ∃ txs, r.chain v s ++ [⟨s + 1, v, txs⟩] ∈ r.knows v (s + 1)
  /-- A block by an honest proposer was built by this rule. -/
  honestBlocks : ∀ v s, ∀ c ∈ r.knows v s, ∀ p a, p ++ [a] <+: c →
    r.world.point.HonestAt a.by_ (r.world.delays a.slot) → p = r.chain a.by_ (a.slot - 1)
  /-- On a network that is on time, what one honest validator knows, all awake ones know a slot
  later. -/
  relay : r.world.log.PSync r.world.point 0 → ∀ v w s, Up r.world v s → Up r.world w (s + 1) →
    r.knows v s ⊆ r.knows w (s + 1)

/-- What users read: the adopted chain without its last `depth` blocks, as the available output.
No evidence. -/
def behaviour : Behaviour V Tx (Lottery V) :=
  { r.world with
    cuts := r.slots
    cutTime := fun s => r.world.delays s
    read := fun c => if c = .available then
      some fun v s => ((r.chain v s).take ((r.chain v s).length - depth)).flatMap Block.txs
      else none
    Item := Empty
    view := fun _ _ => ∅
    convicts := fun _ _ => False
    signer := fun _ => none
    lists := fun _ => []
    forged := fun _ _ => False
    collision := False }

end Run

/-- The model, for a confirmation depth. -/
def model (V : Type) (depth : Nat) : Model V Tx (Lottery V) :=
  ⟨Run V, Run.Follows, fun r => r.behaviour depth⟩

/-- **The named condition on the run**: in every `window` slots in a row, the slots with exactly one
proposer, honest and awake, are more than the slots with a faulty proposer. -/
def Fair (window : Nat) (w : World V (Lottery V)) : Prop :=
  ∀ s, {i | s ≤ i ∧ i < s + window ∧ ∃ v, w.luck i = {v} ∧ Up w v i}.ncard >
    {i | s ≤ i ∧ i < s + window ∧ ∃ v ∈ w.luck i, ¬ w.point.HonestAt v (w.delays i)}.ncard

/-- **What is advertised**: an available ledger, safe and live when sleepy and the lottery is fair
over every `depth` slots. -/
def advert (V : Type) [Fintype V] (depth latency : Nat) : Advert V (Lottery V) where
  Idx := Unit
  idx := ⟨()⟩
  catchUp := depth
  watched _ _ := Finset.univ
  α := 0
  tolerance := none
  sleepy := some
    { θ := 1 / 2, ahead := 0, aheadWatched := 0, fair := Fair depth, chance := fun _ _ _ => True,
      latency := fun _ _ => latency }
  outage := none
  healthy := none

/-- **The claim.** -/
def Claim (V : Type) [Fintype V] [DecidableEq V] (depth latency : Nat) : Prop :=
  Correct (model V depth) (advert V depth latency)

end Consensus.Slate.LongestChain

end
