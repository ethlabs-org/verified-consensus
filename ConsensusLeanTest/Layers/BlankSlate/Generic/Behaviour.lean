module
public import ConsensusLean.Init
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Order.Basic

@[expose] public section

/-! # One run, as the world and its users see it

The generic layer says what a correct protocol is. This file fixes what the claims can talk about: a
*behaviour*, which is everything about one run that does not depend on how a protocol works. Who is
faulty or asleep, what a validator weighs, what the network owes, what was submitted, the luck of
the run, and what each validator shows a user. No blocks, votes, slots, proposers or messages.

A protocol does not write behaviours. A model of executions (`Model`, in `Correct`) reports one for
each of its runs, and a reviewer of the model checks that it reports truthfully. -/

namespace Consensus.Slate

/-- Time, in units. -/
abbrev Time := Nat

/-- A transaction. -/
abbrev Tx := Nat

/-- The three things a user may read. Final is safe on any network, stable survives an outage,
available is live while validators sleep. -/
inductive Output where
  | final
  | stable
  | available
  deriving DecidableEq

/-- Final is read as a prefix of stable, and stable of available. -/
def Output.rank : Output → Nat
  | .final => 0
  | .stable => 1
  | .available => 2

/-- The fraction `num / den`. -/
structure Frac where
  num : Nat
  den : Nat

/-- **The world of one run.** `V` are the validators, and `X` is the luck of the run in the words
of its family of protocols (for example who may propose when). -/
structure World (V X : Type) where
  /-- The validators that the adversary controls by each time. -/
  faulty : Time → Set V
  /-- The validators that are awake at each time. -/
  awake : Time → Set V
  /-- What a validator counts for at each time. -/
  weight : Time → V → Nat
  /-- The bound on the delay of a message, in time units. -/
  delay : Time
  /-- `onTime due b`: whatever is sent or submitted at a time `a` has arrived everywhere by `due a`,
  if `due a ≤ b`. -/
  onTime : (Time → Time) → Time → Prop
  /-- `slowOnTime D g`: what travels in the slow class of service arrives within `D` from `g` on. -/
  slowOnTime : Time → Time → Prop
  /-- No event is later than this. -/
  horizon : Time
  /-- The transactions handed by each time to a validator that was honest and awake then. -/
  submitted : Time → Set Tx
  /-- The transactions handed by each time to any validator, by anyone. -/
  entered : Time → Set Tx
  /-- A signature of the validator was forged by the time. -/
  forged : V → Time → Prop
  /-- Two items had one hash in the run. -/
  collision : Prop
  /-- The luck of the run. -/
  luck : X

/-- **A behaviour**: a world and what its users see. `L` is what a user reads: a ledger, or in a
family that counts in blocks, a chain. -/
structure Behaviour (V L X : Type) extends World V X where
  /-- The number of moments at which a user can look. -/
  moments : Nat
  /-- The time of each moment. Several moments can share a time. -/
  time : Nat → Time
  /-- What validator `v` shows at a moment, for each output. -/
  read : Output → V → Nat → L
  /-- The validators that `v` can prove faulty at a moment, from what it has seen. -/
  blamed : V → Nat → Set V
  /-- The transactions that `v` has seen, by a moment, inside something that a validator faulty by
  then signed. -/
  tainted : V → Nat → Set Tx

namespace World

variable {V X : Type} (w : World V X)

/-- Not controlled by the adversary at `t`. -/
def Honest (v : V) (t : Time) : Prop := v ∉ w.faulty t

/-- **Ready** with catch-up `c`: honest at `t`, and awake for the `c` time units before it. -/
def Ready (c : Time) (v : V) (t : Time) : Prop :=
  w.Honest v t ∧ ∀ u, t ≤ u + c → u ≤ t → v ∈ w.awake u

/-- The weight of a set of validators at `t`. -/
noncomputable def mass (t : Time) (A : Set V) : Nat := ∑ᶠ v ∈ A, w.weight t v

/-- A signature was forged in the run. -/
def forgery : Prop := ∃ v, w.forged v w.horizon

/-- Faults only grow. -/
def FaultsGrow : Prop := ∀ t t', t ≤ t' → w.faulty t ⊆ w.faulty t'

end World

end Consensus.Slate

end
