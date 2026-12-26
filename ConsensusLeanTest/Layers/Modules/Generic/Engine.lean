module
public import ConsensusLeanTest.Layers.Modules.Generic.Claims
public import ConsensusLean.Spec.Model.Conditions
public import ConsensusLean.Spec.Model.System
public import ConsensusLean.Spec.Problem.Properties
public import ConsensusLean.Spec.Problem.Regimes

@[expose] public section

/-! # The claims for protocols with messages, clocks and signatures

Runs are those of the execution model (`ConsensusLean/Spec/Model`), which is unchanged. This file
says which reads are covered there: the terms of `Generic/Claims` for every such protocol.

A protocol offers numbers, and conditions on its *draw*: who was selected for which role, such as
"the proposers of five slots in a row are honest" or "every committee has an honest majority". Such
a condition can see faults, sleep and the draw, but nothing that nodes did. So a protocol cannot
hide a failure of its rules in it. Slots, proposers and committees are not mentioned here. -/

namespace Consensus.Layers.Modules.Engine

open Model

variable {O : OutputSchema}

/-- A condition on who was selected for which role, between two times. -/
abbrev Draw (F : ProtocolFamily O) := ∀ {V : Type} [Fintype V] [DecidableEq V] (E : Env V),
  EnvPoint V → (Fin (Fintype.card V) ≃ V) →
    ((protoOf F E).Role → Finset (Fin (Fintype.card V))) → Time → Time → Prop

/-- The numbers of the outage claim. Times are in message delays. -/
structure OutageNumbers where
  /-- The read must be this much older than the outage. -/
  lag : Nat
  /-- The longest outage. -/
  budget : Nat
  /-- Who was awake this recently, and is not ready, counts against the honest majority. -/
  lookBack : Nat
  /-- The claim starts this long after the outage. -/
  recovery : Nat

/-- What a protocol offers. Times are in message delays. -/
structure Offer (F : ProtocolFamily O) where
  /-- How long a node must have been awake for its reads to be covered. -/
  catchUp : Nat
  /-- Sleepy: the honest awake validators are more than this part of the awake and faulty ones. -/
  θ : ℚ
  /-- Faults up to this much later count already. -/
  ahead : Nat
  /-- Healthy: the faulty validators are less than this part of all. -/
  β : ℚ
  /-- Two conflicting final reads convict this part of all validators. -/
  α : ℚ
  /-- When healthy, messages that the protocol marks as slow arrive within this time. -/
  slowDelay : ℕ+
  /-- A protocol with a stable output must say which outages it survives. -/
  outage : (O.output .stable).isSome → OutageNumbers
  /-- Conditions on the draw that safety needs in each regime. -/
  sleepyDraw : Draw F
  healthyDraw : Draw F
  outageDraw : Draw F
  /-- Liveness can be offered in several versions: more luck, less waiting. -/
  Version : Type
  someVersion : Nonempty Version
  /-- The luck that a version needs, for each output. -/
  luck : Capability → Version → Draw F
  /-- Time until the guarantees hold once the network is good again. -/
  heal : Capability → Version → Nat
  /-- Time until a transaction is in the output. -/
  latency : Capability → Version → Nat

section Run

variable {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (K : Offer F) (rho : Run F E)

/-- `n` message delays. -/
def delays (_ : Run F E) (n : Nat) : Time := (n : Time) * E.ΔAC

/-- A condition on the draw holds on the run. -/
def Drawn (D : Draw F) (a b : Time) : Prop := D E rho.point rho.key rho.sel a b

/-! ## The regimes -/

/-- **Sleepy**: the network is synchronous, and at every time the honest validators that are awake
outnumber the faulty ones. -/
def Sleepy : Prop :=
  rho.log.PSync rho.point 0 ∧ rho.point.SleepyOn K.θ (delays rho K.catchUp) (delays rho K.ahead) 0
    rho.horizon ∧ Drawn rho K.sleepyDraw 0 rho.horizon

/-- **Healthy from `g` on**: the network is synchronous, few validators are faulty, and all honest
ones are awake. -/
def Healthy (g : Time) : Prop :=
  rho.log.PSync rho.point g ∧ rho.point.HealthyOn K.β g rho.horizon ∧
    rho.log.SlowWithin rho.point (delays rho K.slowDelay) g ∧
    Drawn rho K.healthyDraw (max g 0) rho.horizon

/-- **An outage** from `b₀` to `b₁`, after a read at `T`: the network is synchronous before and
after, and participation is sleepy throughout. -/
def Outage (N : OutageNumbers) (T b₀ b₁ : Time) : Prop :=
  let back := delays rho N.lookBack
  (0 ≤ T ∧ T + delays rho N.lag ≤ b₀ ∧ b₀ ≤ b₁ ∧ b₁ ≤ b₀ + delays rho N.budget) ∧
    rho.log.OutageNet rho.point b₀ b₁ ∧
    rho.point.EtaSleepyOn K.θ back (max (delays rho K.catchUp) (back - 1)) (delays rho K.ahead) 0
      rho.horizon ∧ Drawn rho K.outageDraw 0 rho.horizon

/-- When liveness needs luck from, and when the guarantees start, after `g`. -/
def readyFrom (g : Time) : Time := max g 0 + delays rho K.catchUp + 1

def healFrom (c : Capability) (i : K.Version) (g : Time) : Time := max g 0 + delays rho (K.heal c i)

/-- Reads are safe from time `t` on. -/
def SafeFrom (c : Capability) (t : Time) : Prop :=
  Sleepy K rho ∧ t = 0 ∨ ∃ i g, Healthy K rho g ∧ t = healFrom K rho c i g ∧
    Drawn rho (K.luck c i) (readyFrom K rho g) t

/-- Transactions get in from time `t` on, within `d`. -/
def LiveFrom (c : Capability) (t d : Time) : Prop := ∃ i, d = delays rho (K.latency c i) ∧
  (c ≠ .final ∧ Sleepy K rho ∧ Drawn rho (K.luck c i) 0 rho.horizon ∧ t = 0 ∨
    ∃ g, Healthy K rho g ∧ t = healFrom K rho c i g ∧
      Drawn rho (K.luck c i) (readyFrom K rho g) rho.horizon)

/-! ## Which reads are covered

A read is made by a node after some number of events, its *cut*. -/

/-- Cryptography did not fail. -/
def Clean : Prop := ¬ rho.Forgery ∧ ¬ rho.HashCollision

/-- The last cut of time `t`. -/
def cutAt (t : Time) : Nat := Nat.findGreatest (fun i => rho.cutTime i ≤ t) rho.events.length

/-- The node is honest at the cut. -/
def HonestCut (v : V) (i : Nat) : Prop :=
  i ≤ rho.events.length ∧ rho.point.HonestAt v (rho.cutTime i)

/-- The node is honest and has been awake long enough. -/
def ReadyAt (v : V) (t : Time) : Prop := rho.point.Ready (delays rho K.catchUp) v t

/-- Both reads are by ready nodes, from a time on from which reads are safe. -/
def BothSafe (c : Capability) (v : V) (i : Nat) (w : V) (j : Nat) : Prop :=
  Clean rho ∧ ∃ t, SafeFrom K rho c t ∧
    (i ≤ rho.events.length ∧ t ≤ rho.cutTime i ∧ ReadyAt K rho v (rho.cutTime i)) ∧
    (j ≤ rho.events.length ∧ t ≤ rho.cutTime j ∧ ReadyAt K rho w (rho.cutTime j))

/-- What the two nodes had seen convicts `α` of all validators. -/
def Convicts (v : V) (i : Nat) (w : V) (j : Nat) : Prop :=
  (Fintype.card V : ℚ) * K.α ≤ (convicted rho.Slashable (rho.ViewIdx v i ∪ rho.ViewIdx w j)).card

end Run

/-! ## The claims -/

/-- The same service in the execution model. -/
def cap : Service → Capability
  | .final => .final
  | .stable => .stable
  | .available => .available

/-- A ledger, ordered by prefix. -/
def Book : Type := Ledger

instance : LE Book := ⟨fun a b => List.IsPrefix (α := Tx) a b⟩

variable {V : Type} [Fintype V] [DecidableEq V]

/-- What users see: ledgers, at every cut. -/
def system (F : ProtocolFamily O) (E : Env V) : System V Nat Book Tx where
  Run := {rho : Run F E // rho.StructuralValid}
  out c := (O.output (cap c)).map fun g rho v i x => List.IsPrefix (α := Tx) x (rho.1.readIdx g v i)
  has l x := List.Mem x l

/-- **The terms.** For the final output they hold on every run: honest reads agree unless a hash
collided or a part `α` of the validators is convicted, and a node never rolls it back. -/
def terms {F : ProtocolFamily O} (K : Offer F) (E : Env V) : Terms (system F E) where
  honest rho v i := HonestCut rho.1 v i
  agree
    | .final, rho, v, i, w, j => HonestCut rho.1 v i ∧ HonestCut rho.1 w j ∧
        ¬ rho.1.HashCollision ∧ ¬ Convicts K rho.1 v i w j
    | c, rho, v, i, w, j => BothSafe K rho.1 (cap c) v i w j
  keep
    | .final, rho, v, i, w, j => v = w ∧ i ≤ j ∧ HonestCut rho.1 v i ∧ HonestCut rho.1 w j
    | c, rho, v, i, w, j => v = w ∧ i ≤ j ∧ BothSafe K rho.1 (cap c) v i w j
  survive rho v i w j := Clean rho.1 ∧ ∃ (h : (O.output .stable).isSome) (T b₀ b₁ t : Time),
    Outage K rho.1 (K.outage h) T b₀ b₁ ∧ i = cutAt rho.1 T ∧ ReadyAt K rho.1 v T ∧
      b₁ + delays rho.1 (K.outage h).recovery ≤ t ∧ t ≤ rho.1.horizon ∧ j = cutAt rho.1 t ∧
      ReadyAt K rho.1 w t
  due c rho x v i := Clean rho.1 ∧ ∃ s d t t', LiveFrom K rho.1 (cap c) s d ∧
    rho.1.point.SubmittedToSome x t ∧ max t s + E.ΔAC + d ≤ t' ∧ t' ≤ rho.1.horizon ∧
      i = cutAt rho.1 t' ∧ ReadyAt K rho.1 v t'

/-- What holds of ledgers and signatures on every run, besides the claims. As today
(`ConsensusLean/Spec/Correct`, `AlwaysRun`). -/
structure Honesty {F : ProtocolFamily O} {E : Env V} (rho : Run F E)
    (txs : (protoOf F E).Object → List Tx) : Prop where
  /-- No honest read lists a transaction twice. -/
  noRepeats : ∀ c g, O.output c = some g → ∀ v i, HonestCut rho v i → (rho.readIdx g v i).Nodup
  /-- Every transaction in an honest read was submitted, or listed by a faulty validator. -/
  noneInvented : (∀ c g, O.output c = some g → ∀ v i, HonestCut rho v i → ∀ x ∈ rho.readIdx g v i,
      (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
      ∃ o ∈ rho.ViewIdx v i, x ∈ txs o ∧
        ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u) ∨ ¬ Clean rho
  /-- An honest validator is not convicted, unless its signature was forged. -/
  nonFraming : ∀ v d, rho.point.HonestAt v d →
    ¬ rho.Slashable {o | ∃ u i, HonestCut rho u i ∧ rho.cutTime i ≤ d ∧ o ∈ rho.ViewIdx u i} v ∨
      rho.Forged v d

/-- **A correct protocol**, for every finite set of validators and every environment. -/
def Correct (F : ProtocolFamily O) (K : Offer F) (txs : ∀ pub, (F pub).Object → List Tx) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V), Meets (system F E) (terms K E) ∧
    ∀ rho : Run F E, rho.StructuralValid → Honesty rho (txs (pubOf E))

end Consensus.Layers.Modules.Engine
end
