module
public import Slim.Valid
public import Mathlib.Data.PNat.Basic

@[expose] public section

/-! # A correct protocol

`Correct L K`: every valid run meets one table of guarantees (`Table`) under three regimes
(`Healthy`, `Sleepy`, `Outage`), at the numbers `K` the protocol advertises. A guarantee marked "or
a collision" may fail if honest nodes saw two items with one hash. There is no other escape. -/

namespace Slim

/-! ## What a protocol advertises -/

/-- The numbers of a protocol. Durations count message delays. -/
structure Params (Idx : Type) where
  /-- How long a node must have been awake to be ready. -/
  catchUp : Nat
  /-- Ready validators exceed this fraction of the ready and the faulty ones (sleepy, outage). -/
  θ : ℚ
  /-- Fewer than this fraction of all validators is faulty (healthy). -/
  β : ℚ
  /-- Fewer than this fraction of each committee is faulty (healthy). -/
  βK : ℚ
  /-- Conflicting final ledgers convict this fraction of all validators. -/
  α : ℚ
  /-- A stable read is protected if it was made this long before an outage. -/
  lag : Nat
  /-- The longest outage. -/
  budget : Nat
  /-- In an outage, validators awake this recently count against the threshold. -/
  η : Nat
  /-- How long after an outage stable reads are kept again. -/
  recovery : Nat
  /-- How long after a GST each guarantee starts. -/
  heal : Capability → Idx → Nat
  /-- How long a transaction takes, beyond its delivery. -/
  latency : Capability → Idx → Nat
  /-- The delay of slow messages in the healthy regime (`Protocol.slow`). -/
  slowDelay : ℕ+ := 1
  /-- Validators compromised this soon already count as faulty (sleepy, outage). -/
  ahead : Nat
  /-- The same inside a committee. -/
  committeeAhead : Nat

/-- The numbers can be met, and safety outlasts the healthy regime. -/
structure Params.Admissible {Idx : Type} (P : Params Idx) : Prop where
  catchUp_pos : 1 ≤ P.catchUp
  θ_range : 0 ≤ P.θ ∧ P.θ < 1
  β_range : 0 < P.β ∧ 0 < P.βK
  α_range : P.β ≤ P.α ∧ P.α ≤ 1
  budget_pos : 1 ≤ P.budget

/-- The best possible fractions. -/
structure Params.Optimal {Idx : Type} (P : Params Idx) : Prop where
  θ_eq : P.θ = 1 / 2
  β_eq : P.β = 1 / 3
  βK_eq : P.βK = 1 / 2

/-- A pattern of good leaders: in every stretch of `gap` slots there is a slot from which the slots
at all `offsets` are led by honest ready leaders, still honest `hold` delays later. -/
structure Recurrence where
  offsets : List Nat
  offsets_ne : offsets ≠ []
  gap : ℕ+
  hold : Nat

/-- What a protocol advertises: its numbers, and the leaders each capability needs at each index. A
larger index usually asks less of the leaders and promises less. -/
structure Advert where
  Idx : Type
  idx_nonempty : Nonempty Idx
  params : Params Idx
  leaders : Capability → Idx → Recurrence

/-- Who leads, and whose participation counts: a slot length, the role that leads each slot, and the
role whose members the regimes watch at each time (`none`: everybody). -/
structure Leaders {O : OutputSchema} (F : ProtocolFamily O) where
  slotLen : Public → Time
  slotLen_pos : ∀ pub, 0 < slotLen pub
  role : (pub : Public) → Nat → (F pub).Role
  committee : (pub : Public) → Time → Option (F pub).Role

section Run

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {W : World V} (L : Leaders F) (K : Advert) (rho : Run F W)

/-- `n` message delays. -/
def delays (_ : Run F W) (n : Nat) : Time := (n : Time) * W.Δ

/-- Ready for users to read. -/
def Reader (v : V) (t : Time) : Prop := W.Ready (delays rho K.params.catchUp) v t

/-- The committee watched at `t`. -/
def committee (t : Time) : Finset V :=
  match L.committee W.pub t with
  | none => Finset.univ
  | some r => (rho.sel r).map rho.key.toEmbedding

/-- Slot `s` is led well: it has a leader, and every leader is ready when it starts and honest
`hold` delays later. -/
def LedBy (hold : Nat) (s : Nat) : Prop :=
  let t := (s : Time) * L.slotLen W.pub
  let lead := (rho.sel (L.role W.pub s)).map rho.key.toEmbedding
  lead.Nonempty ∧ ∀ v ∈ lead, Reader K rho v t ∧ W.HonestAt v (W.ahead (delays rho hold) t)

/-- The leaders that `cap` needs at `i` recur on `[a, b]`: every stretch of the pattern's length
that fits in `[a, b]` and in the run has its pattern. -/
def LedOn (cap : Capability) (i : K.Idx) (a b : Time) : Prop :=
  let ρ := K.leaders cap i
  let len := L.slotLen W.pub
  let span : Time := ((ρ.gap + ρ.offsets.foldr max 0 : Nat) : Time) * len
  ∀ t, max a 0 ≤ t → t + span ≤ min b W.horizon →
    ∃ s : Nat, t < s * len ∧ s * len ≤ t + (ρ.gap : Nat) * len ∧
      ∀ j ∈ ρ.offsets, LedBy L K rho ρ.hold (s + j)

/-! ## The regimes -/

/-- **Healthy from GST `g`**: synchrony after `g`, with slow messages within `slowDelay` delays;
fewer than `β·n` validators ever compromised, and every honest one awake from `g` on; and fewer than
`βK` of every committee ever compromised. -/
def Healthy (g : Time) : Prop :=
  rho.SyncAfter g W.horizon ∧
  rho.Arrives (F W.pub).slow (delays rho K.params.slowDelay) g W.horizon ∧
  ((W.faulty W.horizon).card : ℚ) < K.params.β * Fintype.card V ∧
  ∀ t, max g 0 ≤ t → t ≤ W.horizon → (∀ v, W.HonestAt v t → W.awake v t = true) ∧
    ((committee L rho t).Nonempty →
      ((W.faulty W.horizon ∩ committee L rho t).card : ℚ) <
        K.params.βK * (committee L rho t).card)

/-- **Sleepy**: synchrony throughout, and at every time a majority (fraction `θ`) among all
validators and inside the committee. Nothing is owed for slow messages. -/
def Sleepy : Prop :=
  let c := delays rho K.params.catchUp
  rho.SyncAfter 0 W.horizon ∧ ∀ t, 0 ≤ t → t ≤ W.horizon →
    W.Majority K.params.θ 0 c (delays rho K.params.ahead) Finset.univ t ∧
    W.Majority K.params.θ 0 c (delays rho K.params.committeeAhead) (committee L rho t) t

/-- **Outage on `[b₀, b₁)`, for reads at `T`**: `T` is `lag` delays before the outage, which lasts at
most `budget` delays. The network keeps every deadline up to `b₀`, and is synchronous after `b₁`.
Participation is as in the sleepy regime with two changes: validators awake in the last `η` delays
count against the threshold unless they have been awake throughout, and the bound holds in every
committee of the last `η` delays. Nothing is owed for slow messages. -/
def Outage (T b₀ b₁ : Time) : Prop :=
  let η := delays rho K.params.η
  let c := max (delays rho K.params.catchUp) (η - 1)
  (0 ≤ T ∧ T + delays rho K.params.lag ≤ b₀ ∧ b₀ ≤ b₁ ∧ b₁ ≤ b₀ + delays rho K.params.budget) ∧
  rho.SyncAfter 0 b₀ ∧ rho.SyncAfter b₁ W.horizon ∧
  ∀ t, 0 ≤ t → t ≤ W.horizon →
    W.Majority K.params.θ η c (delays rho K.params.ahead) Finset.univ t ∧
    ∀ δ, 0 ≤ δ → δ ≤ η → W.Majority K.params.θ η c (delays rho K.params.committeeAhead)
      (committee L rho (max 0 (t - δ))) t

/-! ## The properties -/

/-- Cut `i` exists and is at time `a` or later. -/
def CutFrom (a : Time) (i : Nat) : Prop := i ≤ rho.events.length ∧ a ≤ rho.cutTime i

/-- The reads of `g` by one of `R` only grow, from `a` on. -/
def Grows (R : V → Time → Prop) (g : O.Id) (a : Time) : Prop :=
  ∀ v i j, i ≤ j → CutFrom rho a i → CutFrom rho a j → R v (rho.cutTime i) → R v (rho.cutTime j) →
    rho.read g v i <+: rho.read g v j

/-- From `a` on, ready readers of `g` agree, and what each reads only grows. -/
def Safe (g : O.Id) (a : Time) : Prop :=
  Grows rho (Reader K rho) g a ∧
  ∀ u v i j, CutFrom rho a i → CutFrom rho a j → Reader K rho u (rho.cutTime i) →
    Reader K rho v (rho.cutTime j) → Compatible (rho.read g u i) (rho.read g v j)

/-- Every transaction submitted to an honest awake node is read in `g` by every ready reader once
one delay and `D` have passed since both its submission and `a`. -/
def Live (g : O.Id) (a D : Time) : Prop :=
  ∀ x t t', W.Submitted x t → max t a + W.Δ + D ≤ t' → t' ≤ W.horizon →
    ∀ v, Reader K rho v t' → x ∈ rho.read g v (rho.lastCut t')

open Classical in
/-- Two honest reads of `g` agree, or what the two readers saw convicts `α·n` validators. -/
def Accountable (g : O.Id) : Prop :=
  ∀ u v i j, CutFrom rho 0 i → CutFrom rho 0 j → W.HonestAt u (rho.cutTime i) →
    W.HonestAt v (rho.cutTime j) → Compatible (rho.read g u i) (rho.read g v j) ∨
      (Fintype.card V : ℚ) * K.params.α ≤
        (Finset.univ.filter (rho.Slashable (rho.View u i ∪ rho.View v j))).card

/-! ## The table -/

/-- When readers are ready after GST `g`. -/
def readyFrom (g : Time) : Time := max g 0 + delays rho K.params.catchUp + 1

/-- When the guarantees of `cap` at `i` start after GST `g`. -/
def healFrom (cap : Capability) (i : K.Idx) (g : Time) : Time :=
  max g 0 + delays rho (K.params.heal cap i)

/-- **The guarantees of one run**, at given regimes and a given accountability row.

| ledgers | always | healthy from a GST | sleepy | outage |
|---|---|---|---|---|
| all | `nested`, `nonFraming` | `healthyLive` | | |
| final | `finalMonotone`, `finalAccountable` | | | |
| available, stable | | `healedSafe` | `sleepySafe`, `sleepyLive` | |
| stable | | | | `persists` |

`finalAccountable` and the regime rows hold, or honest nodes saw a hash collision. -/
structure Table (healthy : Time → Prop) (sleepy : Prop) (outage : Time → Time → Time → Prop)
    (accountable : O.Id → Prop) : Prop where
  /-- What honest nodes have seen never convicts a validator that is still honest. -/
  nonFraming : ∀ v d, W.HonestAt v d → ¬ rho.Slashable (rho.Evidence d) v
  /-- Final is a prefix of stable, and stable of available, in every honest read. -/
  nested : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → O.output c₁ = some g₁ → O.output c₂ = some g₂ →
    ∀ v i, i ≤ rho.events.length → W.HonestAt v (rho.cutTime i) →
      rho.read g₁ v i <+: rho.read g₂ v i
  /-- The final ledger of an honest node only grows. -/
  finalMonotone : ∀ g, O.output .final = some g → Grows rho W.HonestAt g 0
  /-- Conflicting final ledgers are accountable, on any network. -/
  finalAccountable : ∀ g, O.output .final = some g → accountable g ∨ rho.HashCollision
  /-- Transactions reach every ledger from the heal point on. -/
  healthyLive : ∀ cap g, O.output cap = some g → ∀ i gst, healthy gst →
    LedOn L K rho cap i (readyFrom K rho gst) W.horizon →
      Live K rho g (healFrom K rho cap i gst) (delays rho (K.params.latency cap i)) ∨
        rho.HashCollision
  /-- The available and stable ledgers are safe. -/
  sleepySafe : ∀ cap g, cap ≠ .final → O.output cap = some g → sleepy →
    Safe K rho g 0 ∨ rho.HashCollision
  /-- Transactions reach the available and stable ledgers. -/
  sleepyLive : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i, sleepy →
    LedOn L K rho cap i 0 W.horizon →
      Live K rho g 0 (delays rho (K.params.latency cap i)) ∨ rho.HashCollision
  /-- After asynchrony, the available and stable ledgers are safe again from the heal point on. -/
  healedSafe : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i gst, healthy gst →
    LedOn L K rho cap i (readyFrom K rho gst) (healFrom K rho cap i gst) →
      Safe K rho g (healFrom K rho cap i gst) ∨ rho.HashCollision
  /-- What a ready node read as stable at `T` is a prefix of what every ready node reads as available
  (as stable, if there is no available ledger) from the recovery point on. Nothing is claimed
  between the start of the outage and that point. -/
  persists : ∀ g, O.output .stable = some g → ∀ T b₀ b₁, outage T b₀ b₁ →
    (∀ v w t, Reader K rho v T → b₁ + delays rho K.params.recovery ≤ t → t ≤ W.horizon →
      Reader K rho w t → rho.read g v (rho.lastCut T) <+:
        rho.read ((O.output .available).getD g) w (rho.lastCut t)) ∨ rho.HashCollision

/-- The guarantees at the regimes of this file. -/
def RunCorrect : Prop :=
  Table L K rho (Healthy L K rho) (Sleepy L K rho) (Outage L K rho) (Accountable K rho)

end Run

/-- **A correct protocol**: admissible numbers, a final or an available ledger, and every valid run
correct, for every finite set of validators in every world. -/
structure Correct {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert) :
    Prop where
  admissible : K.params.Admissible
  serves : O.Serves
  runs : ∀ (V : Type) [Fintype V] [DecidableEq V] (W : World V) (rho : Run F W),
    rho.Valid → RunCorrect L K rho

end Slim

end
