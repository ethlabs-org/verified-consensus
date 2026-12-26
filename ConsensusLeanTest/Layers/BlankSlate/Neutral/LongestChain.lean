module
public import ConsensusLeanTest.Layers.BlankSlate.Generic.Correct
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # N2. A longest-chain protocol

A test that the generic layer is neutral. One output, available. In each slot a lottery makes zero,
one or several validators proposers; a proposer extends a longest chain that it knows; a block is
read once `depth` blocks are on top of it. Definitions and claims only.

What it needed of the generic layer: `SleepyAd.fair`. Safety here assumes something of the lottery,
which the regimes could not say. The lottery is the luck of the run. -/

namespace Consensus.Slate.LongestChain

/-- A block: its slot, its proposer and its transactions. A chain lists its blocks, oldest first. -/
structure Block (V : Type) where
  slot : Nat
  by_ : V
  txs : List Tx

variable {V : Type}

/-- What happens. The luck is the lottery: who may propose in each slot. Slot `s` is time
`s * world.delay`. -/
structure Run (V : Type) where
  world : World V (Nat → Set V)
  slots : Nat
  /-- The chains that a validator knows at the end of a slot. -/
  knows : V → Nat → Set (List (Block V))
  /-- The chain that it has adopted then. -/
  chain : V → Nat → List (Block V)

namespace Run

variable (r : Run V) (depth : Nat)

/-- The time of a slot. -/
def time (s : Nat) : Time := s * r.world.delay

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
  /-- An honest proposer that is awake adds one block to the chain it had adopted. -/
  proposes : ∀ v s, r.world.Honest v (r.time (s + 1)) → v ∈ r.world.awake (r.time (s + 1)) →
    v ∈ r.world.luck (s + 1) → ∃ txs, r.chain v s ++ [⟨s + 1, v, txs⟩] ∈ r.knows v (s + 1)
  /-- A chain by honest proposers only was built by this rule. -/
  honestBlocks : ∀ v s, ∀ c ∈ r.knows v s, ∀ p a, p ++ [a] <+: c →
    r.world.Honest a.by_ (r.time a.slot) → p = r.chain a.by_ (a.slot - 1)
  /-- On a network that is on time, what one honest validator knows, all awake ones know a slot
  later. -/
  relay : r.world.Sync 0 → ∀ v w s, r.world.Honest v (r.time s) →
    w ∈ r.world.awake (r.time (s + 1)) → r.knows v s ⊆ r.knows w (s + 1)

/-- What users read: the adopted chain without its last `depth` blocks. -/
def behaviour : Behaviour V Ledger (Nat → Set V) :=
  { r.world with
    moments := r.slots
    time := r.time
    read := fun _ v s => ⟨((r.chain v s).take ((r.chain v s).length - depth)).flatMap Block.txs⟩
    blamed := fun _ _ => ∅
    tainted := fun _ _ => ∅ }

end Run

/-- The model, for a confirmation depth. -/
def model (V : Type) (depth : Nat) : Model V Ledger (Nat → Set V) :=
  ⟨Run V, Run.Follows, fun r => r.behaviour depth⟩

/-- **The named condition on the run**: in every `window` slots in a row, the slots with exactly one
proposer, honest and awake, are more than the slots with a faulty proposer. -/
def Fair (window : Nat) (w : World V (Nat → Set V)) : Prop :=
  ∀ s, {i | s ≤ i ∧ i < s + window ∧ ∃ v, w.luck i = {v} ∧ w.Honest v (i * w.delay) ∧
      v ∈ w.awake (i * w.delay)}.ncard >
    {i | s ≤ i ∧ i < s + window ∧ ∃ v ∈ w.luck i, v ∈ w.faulty (i * w.delay)}.ncard

/-- **What is advertised**: an available ledger, safe and live when sleepy and the lottery is fair
over every `depth` slots. -/
def advert (V : Type) (depth latency : Nat) : Advert V (Nat → Set V) where
  offers g := g = .available
  catchUp := depth
  watched _ _ := ∅
  α := ⟨0, 1⟩
  tolerance := none
  sleepy := some
    { θ := ⟨1, 2⟩, ahead := 0, fair := Fair depth, chance := fun _ _ => True,
      latency := fun _ => latency }
  outage := none
  healthy := none

/-- **The claim.** -/
def Claim (V : Type) (depth latency : Nat) : Prop :=
  Correct (model V depth) (advert V depth latency)

end Consensus.Slate.LongestChain

end
