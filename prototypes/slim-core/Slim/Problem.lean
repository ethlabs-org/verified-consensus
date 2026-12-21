module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! # What users read, and the world a protocol runs in

Nothing here mentions a protocol. Users read ledgers. A world fixes the message delay, who is
awake, who is compromised, and which transactions are submitted where. -/

namespace Slim

/-- Time, in integer units. Nodes act at every integer time. -/
abbrev Time := Int

/-- A transaction. There are infinitely many, so no node can output them all. -/
abbrev Tx := Nat

/-- A ledger: transactions in order. The model says nothing about their validity. -/
abbrev Ledger := List Tx

/-- One of the two is a prefix of the other. -/
def Compatible (a b : Ledger) : Prop := a <+: b ∨ b <+: a

/-- The three services a protocol may offer: a ledger that is live under low participation, one that
survives a bounded outage, and one that is safe under asynchrony and accountable. -/
inductive Capability where
  | available
  | stable
  | final
  deriving DecidableEq

/-- Final is nested in stable, and stable in available. -/
def Capability.rank : Capability → Nat
  | .final => 0
  | .stable => 1
  | .available => 2

/-- The ledgers a protocol outputs, and which one serves each capability (`none`: not offered). Two
capabilities may share a ledger. -/
structure OutputSchema where
  Id : Type
  output : Capability → Option Id

/-- A final or an available ledger is offered. -/
def OutputSchema.Serves (O : OutputSchema) : Prop :=
  (O.output .final).isSome ∨ (O.output .available).isSome

/-- The world of a run with validators `V`. Faults only grow: from its compromise on, a validator's
key belongs to the adversary for good. A validator in `faulty t` is faulty for every event of time
`t`. -/
structure World (V : Type) where
  /-- The bound on message delay. -/
  Δ : Time
  Δ_pos : 0 < Δ
  awake : V → Time → Bool
  /-- The validators compromised by each time. -/
  faulty : Time → Finset V
  faulty_mono : Monotone faulty
  /-- The run ends here. -/
  horizon : Time
  /-- The transactions users submit to each node at each time. -/
  submit : V → Time → List Tx

namespace World

variable {V : Type} (W : World V)

/-- Not compromised by `t`, hence honest at every earlier time. -/
def HonestAt (v : V) (t : Time) : Prop := v ∉ W.faulty t

/-- Awake now, asleep one unit earlier. -/
def Wakes (v : V) (t : Time) : Prop := W.awake v t = true ∧ W.awake v (t - 1) = false

/-- Awake throughout `[a, b]`. -/
def AwakeOn (v : V) (a b : Time) : Prop := ∀ u, a ≤ u → u ≤ b → W.awake v u = true

/-- Honest at `t`, and awake for the last `c + 1` units (or since time 0). -/
def Ready (c : Time) (v : V) (t : Time) : Prop :=
  W.HonestAt v t ∧ W.AwakeOn v (max 0 (t - c - 1)) t

/-- Submitted by `t` to a node that was honest and awake. -/
def Submitted (x : Tx) (t : Time) : Prop :=
  ∃ v τ, 0 ≤ τ ∧ τ ≤ t ∧ W.HonestAt v τ ∧ W.awake v τ = true ∧ x ∈ W.submit v τ

/-- The time `t + d`, or the horizon if that is earlier. -/
def ahead (d t : Time) : Time := min (t + d) W.horizon

variable [Fintype V] [DecidableEq V]

open Classical in
/-- **Participation at `t`.** Inside `K`, if it is not empty, the validators ready at `t` and still
honest `d` later exceed fraction `θ` of: themselves, those compromised by then, and, with a
look-back `η > 0`, every honest one awake at some time in `[t - η, t]`. -/
noncomputable def Majority (θ : ℚ) (η c d : Time) (K : Finset V) (t : Time) : Prop :=
  let bad := W.faulty (W.ahead d t)
  let ready := {v ∈ K | v ∉ bad ∧ W.AwakeOn v (max 0 (t - c - 1)) t}
  let recent := {v ∈ K | v ∉ bad ∧ 0 < η ∧ ∃ u, max 0 (t - η) ≤ u ∧ u ≤ t ∧ W.awake v u = true}
  K.Nonempty → θ * ((ready ∪ recent ∪ (K ∩ bad)).card : ℚ) < (ready.card : ℚ)

end World

end Slim

end
