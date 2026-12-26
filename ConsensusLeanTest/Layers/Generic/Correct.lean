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
`LiveAgain.Occurs`, `Lasts.Occurs`), and where others can fail, also on a run that goes past a
missed duty (`GoesOn.OccursPast`, `LiveAgain.OccursPast`). Only `LiveAgain.Occurs` asks for reads
that can be compared, which safety is about.

**What a reader has to check.** All this rests on the `System`, and no definition here can tell
whether it is an honest description of the protocol. A reader checks that `draw` holds nothing that
nodes did, that `reached` describes the schedule of the protocol, that a duty counts as missed in
`GoesOn.OccursPast` and `LiveAgain.OccursPast` only if it fell to a faulty node or to nobody who was
awake, and that `shown` describes the run truthfully, above all in `occurs`, `time` and `honest`. If
no moment occurred, or nobody were called honest, `NeverBack` would hold for nothing. `delay` has to
be the bound that the network keeps, and `ready` and `offered` must not depend on what the protocol
did: if an item counted as offered only once it is in every ledger, `Live` would hold for nothing.
And `Convict` has to name a real offence of a positive share of the validators: a ledger with a
`Convict` that always holds is accountable for nothing.

The situations, the luck and the pace are not in the `System`, and a reader checks them too. A
situation must not look at what was read: a run that is `healthy` only if all reads agree is safe
for nothing. And the luck until a duty must look at no later one.

A protocol names its own recovery time (`Pace.heal`), and could name one that no run reaches. So a
claim about recovery also asks for `LiveAgain.Occurs` at every pace that it claims and from every
time `g`: such a run goes on after it has recovered. This does not say that the time is short. A
reader looks at the function itself.

A protocol also names its own luck, and could ask for a duty that a bad run never reaches. Nothing
is claimed about such a run, and another run with the same draw shows that the situation occurs. So
luck has to hold from a bound that `reached` never goes below, for the draws that the protocol
expects (`LiveAgain.from_start`). If a run that gets stuck before duty 1 reports 0, luck from 1 on
is not enough: the bound is 0, before the first duty. Then a stuck run counts as a failure.

An item that is owed was in no honest ledger before it was offered (`Owed`), and an item that is to
be protected was missing from one before (`Protected`). So a ledger that never changes cannot meet
such a claim. -/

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
  /-- The draw of the duties from `a` until `b` allows progress at pace `i`. It looks at no duty
  before `a` or after `b`. It is `True` for a protocol that needs no luck. -/
  holds : Draw → (i : Idx) → (a b : Int) → Prop
  /-- Luck in a stretch is luck in every part of it. So `reached` cannot hide bad runs: with luck
  from the start a guarantee holds whatever `reached` is, if this is never before the start
  (`LiveAgain.from_start`). -/
  part : ∀ {d i a b a' b'}, holds d i a b → a ≤ a' → b' ≤ b → holds d i a' b'

instance {Draw Idx : Type} : CoeFun (Luck Draw Idx) fun _ =>
    Draw → Idx → Int → Int → Prop := ⟨Luck.holds⟩

/-- How fast a ledger is, in message delays, for each index `i` of the draw. -/
structure Pace (Idx : Type) where
  latency : Idx → Nat
  /-- How long after `g`, when messages arrive again, a healthy run has recovered from what happened
  before. It may take longer after a longer disturbance: `n` is `g` in message delays, rounded up. A
  protocol whose time does not depend on `n` promises more. -/
  heal : Idx → (n : Nat) → Nat
  /-- How long a node must be awake before luck counts for it. -/
  catchUp : Nat

variable {V L Item Idx : Type} {S : System V L Item}

/-- `n` message delays in the run. -/
def System.delays (S : System V L Item) (r : S.Run) (n : Nat) : Int := n * (S.shown r).delay

/-- When a healthy run has recovered. -/
def Pace.healed (p : Pace Idx) (S : System V L Item) (r : S.Run) (i : Idx) (g : Int) : Int :=
  let Δ := (S.shown r).delay
  max g 0 + S.delays r (p.heal i ((max g 0 + Δ - 1) / Δ).toNat)

/-- When luck starts to count in a healthy run: at the first moment after every node could catch up.
So the `1` is one unit of time, and no message delay. -/
def Pace.started (p : Pace Idx) (S : System V L Item) (r : S.Run) (g : Int) : Int :=
  max g 0 + S.delays r p.catchUp + 1

/-! ## The guarantees, one by one

Each is about a ledger `f` on a run `r`. A protocol claims those that fit it. -/

/-- **It goes on with whoever is awake.** In a `sleepy` run messages arrive in time and enough of
those awake are honest. An item is owed one message delay and the latency after it was offered, if
the draw was lucky until then. What comes later does not matter. -/
structure GoesOn (sleepy : S.Run → Prop) (lucky : Luck S.Draw Idx) (p : Pace Idx) (r : S.Run)
    (f : V → Nat → L) : Prop where
  safe : sleepy r → (S.shown r).Safe f 0
  live : ∀ i, sleepy r → (S.shown r).Live f 0 (S.delays r (p.latency i + 1)) fun t' =>
    lucky (S.draw r) i (S.reached r 0) (S.reached r t')

/-- **It is safe again after any disturbance.** What a run must be like to be `healthy` from `g` on,
the protocol says. As a rule messages arrive in time from `g` on and few nodes are faulty. -/
def SafeAgain (healthy : S.Run → (g : Int) → Prop) (lucky : Luck S.Draw Idx) (p : Pace Idx)
    (r : S.Run) (f : V → Nat → L) : Prop :=
  ∀ i g, healthy r g →
    lucky (S.draw r) i (S.reached r (p.started S r g)) (S.reached r (p.healed S r i g)) →
    (S.shown r).Safe f (p.healed S r i g)

/-- **It is live again after any disturbance**: an item that is due at `t'` is in, if the draw was
lucky from the duty that the run had reached when messages arrived again, until the one that it has
reached at `t'`. What comes later does not matter. -/
def LiveAgain (healthy : S.Run → (g : Int) → Prop) (lucky : Luck S.Draw Idx) (p : Pace Idx)
    (r : S.Run) (f : V → Nat → L) : Prop :=
  ∀ i g, healthy r g → (S.shown r).Live f (p.healed S r i g) (S.delays r (p.latency i + 1))
    fun t' => lucky (S.draw r) i (S.reached r (p.started S r g)) (S.reached r t')

/-- With luck from the start of the schedule a protocol is live again, whatever `reached` is. -/
theorem LiveAgain.from_start {healthy : S.Run → (g : Int) → Prop} {lucky : Luck S.Draw Idx}
    {p : Pace Idx} {r : S.Run} {f : V → Nat → L} (h : LiveAgain healthy lucky p r f) {i : Idx}
    {g a : Int} (hg : healthy r g) (ha : a ≤ S.reached r (p.started S r g)) :
    (S.shown r).Live f (p.healed S r i g) (S.delays r (p.latency i + 1))
      fun t' => lucky (S.draw r) i a (S.reached r t') :=
  fun x t t' hx ht hl hw => h i g hg x t t' hx ht hl (lucky.part hw ha (Int.le_refl _))

/-- **It lasts through an outage.** Between `b₀` and `b₁` no message need arrive, and `T` is long
enough before `b₀`. What was read at `T` is in every ready read of the ledger `later` from
`recovery` delays after the outage on. If the protocol does not serve that one, it is in every ready
read of this one: `later` has to name the right ledger. A protocol whose stable and available
ledgers differ can claim it for both. -/
def Lasts (later : Service) (outage : S.Run → (T b₀ b₁ : Int) → Prop) (recovery : Nat) (r : S.Run)
    (f : V → Nat → L) : Prop :=
  ∀ T b₀ b₁, outage r T b₀ b₁ →
    (S.shown r).Kept f (((S.read later).map (· r)).getD f) T (b₁ + S.delays r recovery)

/-- **It is never taken back**: an honest node's reads only grow. A conflict convicts validators,
between two reads or inside one. -/
structure NeverBack (Convict : S.Run → V → Nat → V → Nat → Prop) (r : S.Run) (f : V → Nat → L) :
    Prop where
  grows : (S.shown r).GrowsAmong (S.shown r).honest f 0
  accountable : (S.shown r).Accountable (Convict r) f
  proper : ∀ v i, (S.shown r).occurs i → (S.shown r).honest v ((S.shown r).time i) →
    (S.shown r).ledgers.proper (f v i) ∨ Convict r v i v i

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

/-! ## The situations occur

Without these a claim may be empty. Each asks for a run that follows the rules, in which
cryptography holds and something is at stake (`Shown.Owed`, `Shown.Compared`, `Shown.Protected`). -/

/-- The run follows the rules, and cryptography holds in it. -/
def System.Clean (S : System V L Item) (r : S.Run) : Prop := S.Rules r ∧ ¬ S.broken r

/-- The run `r` shows that a protocol goes on, with an item due at `t'`. -/
structure GoesOn.Shows (S : System V L Item) (sleepy : S.Run → Prop) (lucky : Luck S.Draw Idx)
    (p : Pace Idx) (f : S.Run → V → Nat → L) (i : Idx) (r : S.Run) (t' : Int) : Prop where
  clean : S.Clean r
  isSleepy : sleepy r
  isLucky : lucky (S.draw r) i (S.reached r 0) (S.reached r t')
  owed : (S.shown r).Owed (f r) 0 (S.delays r (p.latency i + 1)) t'

/-- **The run `r` shows that a protocol recovers**, with an item due at `t'`. It is healthy from `g`
on. It was not healthy from any time so early that luck would have started to count before `g`. So
the disturbance lasted until `g`, and `g` is no time that the run could just as well have started
from. The item was offered after the run had recovered. -/
structure LiveAgain.Shows (S : System V L Item) (healthy : S.Run → (g : Int) → Prop)
    (lucky : Luck S.Draw Idx) (p : Pace Idx) (f : S.Run → V → Nat → L) (i : Idx) (g : Int)
    (r : S.Run) (t' : Int) : Prop where
  clean : S.Clean r
  isHealthy : healthy r g
  disturbed : ∀ g', 0 ≤ g' → p.started S r g' < g → ¬ healthy r g'
  isLucky : lucky (S.draw r) i (S.reached r (p.started S r g)) (S.reached r t')
  owed : (S.shown r).Owed (f r) (p.healed S r i g) (S.delays r (p.latency i + 1)) t'
  compared : (S.shown r).Compared (p.healed S r i g)

/-- **The run goes past a duty that was `missed`**, between two times: one that fell to a faulty
node, or to nobody who was awake. -/
def System.Passes (S : System V L Item) (missed : S.Draw → (duty : Int) → Prop) (r : S.Run)
    (a b : Int) : Prop :=
  ∃ d, S.reached r a ≤ d ∧ d < S.reached r b ∧ missed (S.draw r) d

/-- **A sleepy run occurs** that is lucky at pace `i`, with a new item owed. -/
def GoesOn.Occurs (S : System V L Item) (sleepy : S.Run → Prop) (lucky : Luck S.Draw Idx)
    (p : Pace Idx) (s : Service) (i : Idx) : Prop :=
  ∃ f r t', S.read s = some f ∧ Shows S sleepy lucky p f i r t'

/-- **It occurs also when others fail**: while the item is owed, or before, the run goes past a
missed duty. A protocol that waits for ever for a faulty node has no such run. -/
def GoesOn.OccursPast (S : System V L Item) (sleepy : S.Run → Prop) (lucky : Luck S.Draw Idx)
    (p : Pace Idx) (missed : S.Draw → Int → Prop) (s : Service) (i : Idx) : Prop :=
  ∃ f r t', S.read s = some f ∧ Shows S sleepy lucky p f i r t' ∧ S.Passes missed r 0 t'

/-- **A run that recovers from a disturbance until `g` occurs**, lucky at pace `i`. -/
def LiveAgain.Occurs (S : System V L Item) (healthy : S.Run → (g : Int) → Prop)
    (lucky : Luck S.Draw Idx) (p : Pace Idx) (s : Service) (i : Idx) (g : Int) : Prop :=
  ∃ f r t', S.read s = some f ∧ Shows S healthy lucky p f i g r t'

/-- **It occurs also when others fail**: after messages arrive again the run goes past a missed
duty. -/
def LiveAgain.OccursPast (S : System V L Item) (healthy : S.Run → (g : Int) → Prop)
    (lucky : Luck S.Draw Idx) (p : Pace Idx) (missed : S.Draw → Int → Prop) (s : Service)
    (i : Idx) (g : Int) : Prop :=
  ∃ f r t', S.read s = some f ∧ Shows S healthy lucky p f i g r t' ∧
    S.Passes missed r (p.started S r g) t'

/-- **An outage occurs**, with a read to protect before it and a reader after it. -/
def Lasts.Occurs (S : System V L Item) (outage : S.Run → (T b₀ b₁ : Int) → Prop)
    (recovery : Nat) (s : Service) : Prop :=
  ∃ f r T b₀ b₁, S.read s = some f ∧ S.Clean r ∧ outage r T b₀ b₁ ∧ b₀ < b₁ ∧
    (S.shown r).Protected (f r) T (b₁ + S.delays r recovery)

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
