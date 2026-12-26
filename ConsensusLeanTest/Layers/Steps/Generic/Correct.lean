module
public import ConsensusLeanTest.Layers.Steps.Generic.Problem

@[expose] public section

/-! # What a correct protocol guarantees

One definition for each guarantee. A protocol claims for each ledger that it serves the guarantees
that fit (`System.Always`, `System.Promises`), and gives no numbers for the others.

A `System` is a protocol in its world: the runs that can happen and what users see of each. The
guarantees hold in certain situations. A situation speaks about the network, the faults, who is
awake and who was drawn for which duty, never about what the protocol did. For the full execution
model all of them are fixed in `Model`, except the draw, which a family of protocols describes. -/

namespace Consensus.Layers.Steps

/-- A protocol in its world. -/
structure System (V L Item : Type) where
  Run : Type
  /-- The run follows the rules of the protocol and of the world. -/
  Rules : Run → Prop
  shown : Run → Shown V L Item
  /-- Cryptography failed in the run. -/
  broken : Run → Prop

/-- The draw of duties from time `a` until `b`, or until the run ends, allows progress at pace `i`.
It is `True` for a protocol that needs no luck. -/
abbrev Luck {V L Item : Type} (S : System V L Item) (Idx : Type) :=
  S.Run → (i : Idx) → (a : Int) → (b : Option Int) → Prop

/-- How fast a ledger is, in message delays, for each index `i` of the draw. -/
structure Pace (Idx : Type) where
  latency : Idx → Nat
  /-- How long after messages arrive again a healthy run has recovered from what happened before. -/
  heal : Idx → Nat
  /-- How long a node must be awake before luck counts for it. -/
  catchUp : Nat

variable {V L Item Idx : Type} {S : System V L Item}

/-- `n` message delays in the run. -/
def System.delays (S : System V L Item) (r : S.Run) (n : Nat) : Int := n * (S.shown r).delay

/-- When a healthy run has recovered. -/
def Pace.healed (p : Pace Idx) (S : System V L Item) (r : S.Run) (i : Idx) (g : Int) : Int :=
  max g 0 + S.delays r (p.heal i)

/-- When luck starts to count in a healthy run. -/
def Pace.started (p : Pace Idx) (S : System V L Item) (r : S.Run) (g : Int) : Int :=
  max g 0 + S.delays r p.catchUp + 1

/-! ## The guarantees, one by one

Each is about a ledger `f` on a run `r`. A protocol claims those that fit it. -/

/-- **It goes on with whoever is awake.** In a `sleepy` run messages arrive in time and enough of
those awake are honest. An item is owed one message delay and the latency after it was offered. -/
structure GoesOn (sleepy : S.Run → Prop) (lucky : Luck S Idx) (p : Pace Idx) (r : S.Run)
    (f : V → Nat → L) : Prop where
  safe : sleepy r → (S.shown r).Safe f 0
  live : ∀ i, sleepy r → lucky r i 0 none → (S.shown r).Live f 0 (S.delays r (p.latency i + 1))

/-- **It is safe again after any disturbance.** In a run that is `healthy` from `g` on, messages
arrive in time from `g` on, few nodes are faulty, and all honest ones are awake. -/
def SafeAgain (healthy : S.Run → (g : Int) → Prop) (lucky : Luck S Idx) (p : Pace Idx) (r : S.Run)
    (f : V → Nat → L) : Prop :=
  ∀ i g, healthy r g → lucky r i (p.started S r g) (some (p.healed S r i g)) →
    (S.shown r).Safe f (p.healed S r i g)

/-- **It is live again after any disturbance.** -/
def LiveAgain (healthy : S.Run → (g : Int) → Prop) (lucky : Luck S Idx) (p : Pace Idx) (r : S.Run)
    (f : V → Nat → L) : Prop :=
  ∀ i g, healthy r g → lucky r i (p.started S r g) none →
    (S.shown r).Live f (p.healed S r i g) (S.delays r (p.latency i + 1))

/-- **It lasts through an outage.** Between `b₀` and `b₁` no message need arrive, and `T` is long
enough before `b₀`. What was read at `T` is in every ready read of the available ledger, or of this
one if there is no other, from `recovery` delays after the outage on. -/
def Lasts (outage : S.Run → (T b₀ b₁ : Int) → Prop) (recovery : Nat) (r : S.Run)
    (f : V → Nat → L) : Prop :=
  ∀ T b₀ b₁, outage r T b₀ b₁ →
    (S.shown r).Kept f (((S.shown r).read .available).getD f) T (b₁ + S.delays r recovery)

/-- **It is never taken back**: an honest node's reads only grow, and a conflict convicts
validators. -/
structure NeverBack (Convict : S.Run → V → Nat → V → Nat → Prop) (r : S.Run) (f : V → Nat → L) :
    Prop where
  grows : (S.shown r).GrowsAmong (S.shown r).honest f 0
  accountable : (S.shown r).Accountable (Convict r) f

/-! ## Claims about a protocol -/

/-- The ledger for service `s`, if the protocol has one, has the guarantee `G` on every run. -/
def System.Always (S : System V L Item) (s : Service) (G : S.Run → (V → Nat → L) → Prop) : Prop :=
  ∀ r, S.Rules r → ∀ f, (S.shown r).read s = some f → G r f

/-- The same, except on runs in which cryptography failed. -/
def System.Promises (S : System V L Item) (s : Service) (G : S.Run → (V → Nat → L) → Prop) : Prop :=
  S.Always s fun r f => S.broken r ∨ G r f

/-- **The ledgers fit together**, on every run: each is below the next one that the protocol serves
(final, stable, available), and none lists an item twice. -/
structure Fit (S : System V L Item) : Prop where
  nested : ∀ r, S.Rules r → ∀ c c' f g, (c = .final ∧ c' ≠ .final ∨ c = .stable ∧ c' = .available) →
    (S.shown r).read c = some f → (S.shown r).read c' = some g → (S.shown r).Nested f g
  distinct : ∀ r, S.Rules r → ∀ c f, (S.shown r).read c = some f → ∀ v i, (S.shown r).occurs i →
    (S.shown r).honest v ((S.shown r).time i) → (S.shown r).ledgers.distinct (f v i)

/-- **The situation occurs**: some run in which cryptography holds is in it, with `stake` at stake.
Without this a claim about the situation may be empty. -/
def Occurs (S : System V L Item) (situation : S.Run → Prop) (stake : Shown V L Item → Prop) :
    Prop :=
  ∃ r, S.Rules r ∧ ¬ S.broken r ∧ situation r ∧ stake (S.shown r)

end Consensus.Layers.Steps
end
