module
public import ConsensusLeanTest.Layers.Generic.Problem

@[expose] public section

/-! # What a correct protocol guarantees

One definition for each guarantee. A protocol claims for each ledger that it serves the guarantees
that fit (`System.Always`, `System.Promises`), and gives no numbers for the others.

A `System` is a protocol in its world: the runs that can happen and what users see of each. The
guarantees hold in certain situations. A situation speaks about the network, the faults, who is
awake and who was drawn for which duty, never about what the protocol did. A small protocol says
itself what its situations are. For protocols with fixed times for their duties, `Layers/Execution`
fixes them once, except the draw.

**When a claim says something.** A guarantee about a ledger that does not exist holds for nothing.
So a claim also says that the protocol serves the ledger (`System.Serves`), and which ledgers it
serves does not depend on the run (`System.read`). The luck that a claim asks for is a condition on
the draw of the run (`System.draw`), counted from the duty that the run has reached
(`System.reached`), and on nothing else in the run. And a claim says that each of its situations
occurs, on a run with a reader and with something that is owed or to be protected (`GoesOn.Occurs`,
`LiveAgain.Occurs`, `Lasts.Occurs`). Only `LiveAgain.Occurs` asks for reads that can be compared,
which safety is about.

**What a reader has to check.** All this rests on the `System`, and no definition here can tell
whether it is an honest description of the protocol. A reader checks that `draw` holds nothing that
nodes did, that `reached` describes the schedule of the protocol, and that `shown` describes the run
truthfully, above all in `occurs`, `time` and `honest`. If no moment occurred, or nobody were called
honest, `NeverBack` would hold for nothing. The moments at which something is read (`last`, and
those of `Compared`, `Owed` and `Protected`) have to occur. And `Convict` has to name a real offence
of a positive share of the validators: a ledger with a `Convict` that always holds is accountable
for nothing.

A protocol names its own recovery time (`Pace.heal`), and could name one that no run reaches. So a
claim about recovery also asks for `LiveAgain.Occurs` at every pace and from every time `g`: such a
run goes on after it has recovered. This does not say that the time is short. A reader looks at the
function itself.

A protocol also names its own luck, and could ask for a duty that a bad run never reaches. Nothing
is claimed about such a run, and another run with the same draw shows that the situation occurs. So
luck has to hold from a bound that `reached` never goes below, for the draws that the protocol
expects (`LiveAgain.from_start`). If a run that gets stuck before duty 1 reports 0, luck from 1 on
is not enough: the bound is 0, before the first duty. Then a stuck run counts as a failure.

`Owed` and `Protected` are about the situation, and not about what was read. So a ledger that never
changes could pass. A reader checks this in the runs that show `Occurs`: the item that is owed is in
no ledger before it was offered, and the read that is protected has more than every ledger has at
the start. -/

namespace Consensus.Layers

/-- A protocol in its world. -/
structure System (V L Item : Type) where
  Run : Type
  /-- The run follows the rules of the protocol and of the world. -/
  Rules : Run → Prop
  shown : Run → Shown V L Item
  /-- Cryptography failed in the run. -/
  broken : Run → Prop
  /-- What a node reads at a moment of a run, for each ledger that the protocol serves. Which
  ledgers it serves is the same on every run. -/
  read : Service → Option (Run → V → Nat → L)
  /-- What luck may depend on: who is faulty, who is awake and who was drawn for which duty. It
  holds nothing that nodes did. -/
  Draw : Type
  draw : Run → Draw
  /-- How far the schedule of duties has come by a time. If duties have fixed times it is the time.
  Otherwise it depends on the run, such as the last iteration that an honest node has started. -/
  reached : Run → Int → Int

/-- **Luck.** It depends on the draw, and on how far the schedule has come. -/
structure Luck (Draw Idx : Type) where
  /-- The draw of the duties from `a` until `b`, or until the run ends, allows progress at pace `i`.
  It is `True` for a protocol that needs no luck. -/
  holds : Draw → (i : Idx) → (a : Int) → (b : Option Int) → Prop
  /-- Luck until the end is luck from every later duty on and until any other. So `reached` cannot
  hide bad runs: with luck from the start until the end a guarantee holds whatever `reached` is, if
  this is never before the start (`LiveAgain.from_start`). -/
  later : ∀ {d i a a' b}, holds d i a none → a ≤ a' → holds d i a' b

instance {Draw Idx : Type} : CoeFun (Luck Draw Idx) fun _ =>
    Draw → Idx → Int → Option Int → Prop := ⟨Luck.holds⟩

/-- How fast a ledger is, in message delays, for each index `i` of the draw. -/
structure Pace (Idx : Type) where
  latency : Idx → Nat
  /-- How long after `g`, when messages arrive again, a healthy run has recovered from what happened
  before. It may take longer after a longer disturbance. A protocol whose time does not depend on
  `g` promises more. -/
  heal : Idx → (g : Int) → Nat
  /-- How long a node must be awake before luck counts for it. -/
  catchUp : Nat

variable {V L Item Idx : Type} {S : System V L Item}

/-- `n` message delays in the run. -/
def System.delays (S : System V L Item) (r : S.Run) (n : Nat) : Int := n * (S.shown r).delay

/-- When a healthy run has recovered. -/
def Pace.healed (p : Pace Idx) (S : System V L Item) (r : S.Run) (i : Idx) (g : Int) : Int :=
  max g 0 + S.delays r (p.heal i g)

/-- When luck starts to count in a healthy run. -/
def Pace.started (p : Pace Idx) (S : System V L Item) (r : S.Run) (g : Int) : Int :=
  max g 0 + S.delays r p.catchUp + 1

/-! ## The guarantees, one by one

Each is about a ledger `f` on a run `r`. A protocol claims those that fit it. -/

/-- **It goes on with whoever is awake.** In a `sleepy` run messages arrive in time and enough of
those awake are honest. An item is owed one message delay and the latency after it was offered. -/
structure GoesOn (sleepy : S.Run → Prop) (lucky : Luck S.Draw Idx) (p : Pace Idx) (r : S.Run)
    (f : V → Nat → L) : Prop where
  safe : sleepy r → (S.shown r).Safe f 0
  live : ∀ i, sleepy r → lucky (S.draw r) i 0 none →
    (S.shown r).Live f 0 (S.delays r (p.latency i + 1))

/-- **It is safe again after any disturbance.** In a run that is `healthy` from `g` on, messages
arrive in time from `g` on, few nodes are faulty, and all honest ones are awake. -/
def SafeAgain (healthy : S.Run → (g : Int) → Prop) (lucky : Luck S.Draw Idx) (p : Pace Idx)
    (r : S.Run) (f : V → Nat → L) : Prop :=
  ∀ i g, healthy r g →
    lucky (S.draw r) i (S.reached r (p.started S r g)) (some (S.reached r (p.healed S r i g))) →
    (S.shown r).Safe f (p.healed S r i g)

/-- **It is live again after any disturbance.** The luck has to go on until the run ends. If leaders
are drawn at random, it almost surely does not in a run without end. -/
def LiveAgain (healthy : S.Run → (g : Int) → Prop) (lucky : Luck S.Draw Idx) (p : Pace Idx)
    (r : S.Run) (f : V → Nat → L) : Prop :=
  ∀ i g, healthy r g → lucky (S.draw r) i (S.reached r (p.started S r g)) none →
    (S.shown r).Live f (p.healed S r i g) (S.delays r (p.latency i + 1))

/-- With luck from the start of the schedule until the end a protocol is live again, whatever
`reached` is. -/
theorem LiveAgain.from_start {healthy : S.Run → (g : Int) → Prop} {lucky : Luck S.Draw Idx}
    {p : Pace Idx} {r : S.Run} {f : V → Nat → L} (h : LiveAgain healthy lucky p r f) {i : Idx}
    {g a : Int} (hg : healthy r g) (hl : lucky (S.draw r) i a none)
    (ha : a ≤ S.reached r (p.started S r g)) :
    (S.shown r).Live f (p.healed S r i g) (S.delays r (p.latency i + 1)) :=
  h i g hg (lucky.later hl ha)

/-- **It lasts through an outage.** Between `b₀` and `b₁` no message need arrive, and `T` is long
enough before `b₀`. What was read at `T` is in every ready read of the ledger `later` from
`recovery` delays after the outage on. If the protocol does not serve that one, it is in every ready
read of this one. A protocol whose stable and available ledgers differ can claim it for both. -/
def Lasts (later : Service) (outage : S.Run → (T b₀ b₁ : Int) → Prop) (recovery : Nat) (r : S.Run)
    (f : V → Nat → L) : Prop :=
  ∀ T b₀ b₁, outage r T b₀ b₁ →
    (S.shown r).Kept f (((S.read later).map (· r)).getD f) T (b₁ + S.delays r recovery)

/-- **It is never taken back**: an honest node's reads only grow, and a conflict convicts
validators. -/
structure NeverBack (Convict : S.Run → V → Nat → V → Nat → Prop) (r : S.Run) (f : V → Nat → L) :
    Prop where
  grows : (S.shown r).GrowsAmong (S.shown r).honest f 0
  accountable : (S.shown r).Accountable (Convict r) f

/-! ## Claims about a protocol -/

/-- **The protocol has a ledger for service `s`.** Without this the two definitions below say
nothing. -/
def System.Serves (S : System V L Item) (s : Service) : Prop := (S.read s).isSome

/-- The ledger for service `s`, if the protocol has one, has the guarantee `G` on every run. -/
def System.Always (S : System V L Item) (s : Service) (G : S.Run → (V → Nat → L) → Prop) : Prop :=
  ∀ f, S.read s = some f → ∀ r, S.Rules r → G r (f r)

/-- The same, except on runs in which cryptography failed. -/
def System.Promises (S : System V L Item) (s : Service) (G : S.Run → (V → Nat → L) → Prop) : Prop :=
  S.Always s fun r f => S.broken r ∨ G r f

/-- **The ledgers fit together**, on every run: each is below the next one that the protocol serves
(final, stable, available), and none lists an item twice. -/
structure Fit (S : System V L Item) : Prop where
  nested : ∀ c c' f g, (c = .final ∧ c' ≠ .final ∨ c = .stable ∧ c' = .available) →
    S.read c = some f → S.read c' = some g → ∀ r, S.Rules r → (S.shown r).Nested (f r) (g r)
  distinct : ∀ c f, S.read c = some f → ∀ r, S.Rules r → ∀ v i, (S.shown r).occurs i →
    (S.shown r).honest v ((S.shown r).time i) → (S.shown r).ledgers.distinct (f r v i)

/-! ## The situations occur

Without these a claim may be empty. Each asks for a run that follows the rules, in which
cryptography holds and something is at stake (`Shown.Owed`, `Shown.Compared`, `Shown.Protected`). -/

/-- The run follows the rules, and cryptography holds in it. -/
def System.Clean (S : System V L Item) (r : S.Run) : Prop := S.Rules r ∧ ¬ S.broken r

/-- **A sleepy run occurs** that is lucky at pace `i`, with an item owed. -/
def GoesOn.Occurs (S : System V L Item) (sleepy : S.Run → Prop) (lucky : Luck S.Draw Idx)
    (p : Pace Idx) (i : Idx) : Prop :=
  ∃ r, S.Clean r ∧ sleepy r ∧ lucky (S.draw r) i 0 none ∧
    (S.shown r).Owed 0 (S.delays r (p.latency i + 1))

/-- **A run that is healthy from `g` occurs**, lucky at pace `i` until its end. So it also has
the luck that `SafeAgain` asks for (`Luck.later`). After it has recovered an item is owed and
readers can be compared. -/
def LiveAgain.Occurs (S : System V L Item) (healthy : S.Run → (g : Int) → Prop)
    (lucky : Luck S.Draw Idx) (p : Pace Idx) (i : Idx) (g : Int) : Prop :=
  ∃ r, S.Clean r ∧ healthy r g ∧ lucky (S.draw r) i (S.reached r (p.started S r g)) none ∧
    (S.shown r).Owed (p.healed S r i g) (S.delays r (p.latency i + 1)) ∧
    (S.shown r).Compared (p.healed S r i g)

/-- **An outage occurs**, with a read to protect before it and a reader after it. -/
def Lasts.Occurs (S : System V L Item) (outage : S.Run → (T b₀ b₁ : Int) → Prop)
    (recovery : Nat) : Prop :=
  ∃ r T b₀ b₁, S.Clean r ∧ outage r T b₀ b₁ ∧ b₀ < b₁ ∧
    (S.shown r).Protected T (b₁ + S.delays r recovery)

/-! ## A run cut short -/

/-- **A run cut short is a run.** For every run and every time `b` that it reaches there is a run
that follows the rules and ends at `b`, in which every node reads the same at the end of every time
up to `b`. If cryptography has not failed in the shorter run, the guarantees can be applied to it,
wherever their own assumptions hold in it. This definition does not say that it has not failed. -/
def System.CutShort (S : System V L Item) : Prop :=
  ∀ r, S.Rules r → ∀ b, 0 ≤ b → (S.shown r).lasts b → ∃ r', S.Rules r' ∧
    (∀ t, (S.shown r').lasts t ↔ t ≤ b) ∧ ∀ s f, S.read s = some f → ∀ v t, t ≤ b →
      f r' v ((S.shown r').last t) = f r v ((S.shown r).last t)

end Consensus.Layers
end
