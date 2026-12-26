module
public import ConsensusLean.Init
public import Mathlib.Order.Defs.PartialOrder

@[expose] public section

/-! # What a protocol must guarantee

Users read outputs. An output shows them a *position*: a ledger, or the block at the end of a
chain. Positions are ordered, and `x ≤ y` means that `y` extends `x`. A protocol has up to three
outputs: *final*, *stable* and *available*, from the most careful to the fastest.

This file says what is claimed about outputs, for every protocol and at every level of detail. It
does not say when: each level states in its own words which reads are covered (`Terms`), because a
protocol on paper has no messages and one with messages has no good slots. -/

namespace Consensus.Layers.Modules

/-- Two positions are on one chain. -/
def OneChain {P : Type} [LE P] (x y : P) : Prop := x ≤ y ∨ y ≤ x

/-- The services of a protocol. -/
inductive Service where
  | final
  | stable
  | available
  deriving DecidableEq

/-- The more careful service has the smaller number. -/
def Service.rank : Service → Nat
  | final => 0
  | stable => 1
  | available => 2

/-- What users see of the runs of a protocol, with validators `V`, times `T`, positions `P`, and
items `X` that users wait for, such as transactions. -/
structure System (V T P X : Type) where
  /-- The runs: everything that can happen when the honest validators follow the protocol. -/
  Run : Type
  /-- The outputs it has. `o r v t x`: in run `r`, node `v` shows position `x` at time `t`. A node
  that shows a position shows all earlier ones too. Two services may share one output. -/
  out : Service → Option (Run → V → T → P → Prop)
  /-- The position contains the item. -/
  has : P → X → Prop

/-- **The terms** under which a level makes the claims: which reads are covered. This is the part
that a reader has to judge for each level. -/
structure Terms {V T P X : Type} (S : System V T P X) where
  /-- The node counts as an honest reader. -/
  honest : S.Run → V → T → Prop
  /-- What `v` reads at `t` and `w` reads at `u` must agree. -/
  agree : Service → S.Run → V → T → V → T → Prop
  /-- What `v` reads at `t`, `w` must still read at `u`. -/
  keep : Service → S.Run → V → T → V → T → Prop
  /-- What `v` reads as stable at `t`, `w` must read as available at `u`, after an outage. -/
  survive : S.Run → V → T → V → T → Prop
  /-- By time `t` node `v` must show the item. -/
  due : Service → S.Run → X → V → T → Prop

/-- **The claims.** -/
structure Meets {V T P X : Type} [LE P] (S : System V T P X) (A : Terms S) : Prop where
  /-- Final is never ahead of stable, nor stable of available. -/
  nested : ∀ c c' o o', c.rank < c'.rank → S.out c = some o → S.out c' = some o' →
    ∀ r v t x, A.honest r v t → o r v t x → o' r v t x
  /-- **Safety**: covered reads are on one chain. -/
  agree : ∀ c o, S.out c = some o → ∀ r v t w u x y, A.agree c r v t w u →
    o r v t x → o r w u y → OneChain x y
  /-- **No rollback**: covered reads stay. -/
  keep : ∀ c o, S.out c = some o → ∀ r v t w u x, A.keep c r v t w u → o r v t x → o r w u x
  /-- **Outages**: the stable output survives them. -/
  survive : ∀ o, S.out .stable = some o → ∀ r v t w u x, A.survive r v t w u →
    o r v t x → (S.out .available).getD o r w u x
  /-- **Liveness**: what is due is shown. -/
  live : ∀ c o, S.out c = some o → ∀ r i v t, A.due c r i v t → ∃ x, o r v t x ∧ S.has x i

end Consensus.Layers.Modules
end
