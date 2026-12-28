module
public import ConsensusLeanLayers.Generic.Problem

@[expose] public section

/-! # What a correct protocol guarantees

**Not certified**: what we certify is in `Challenge.lean` (`layers/DESIGN.md`).

One definition for each guarantee. A protocol claims for each ledger that it serves the guarantees
that fit (`System.Always`), and gives no numbers for the others.

A `System` is a protocol in its world: the runs that can happen and what users see of each. The
guarantees hold in certain situations. A situation speaks about the network, the faults, who is
awake and who was drawn for which duty, never about what the protocol did. A small protocol says
itself what its situations are. For protocols with fixed times for their duties, `Layers/Execution`
fixes them once, except the draw.

**Every situation has an end.** `sleepy r t` says that the run was sleepy until time `t`, and
nothing about what came later. Then the guarantee holds until `t`. So a run that goes bad loses no
guarantee about what was read before, and a protocol whose luck runs out for certain one day still
promises something. Cryptography, too, only has to hold until `t` (`System.broken`).

**When a claim says something.** A guarantee about a ledger that does not exist holds for nothing.
So a claim also says that the protocol serves the ledger (`System.Serves`), and which ledgers it
serves does not depend on the run (`System.read`). The luck that a claim asks for is a condition on
the draw of the run (`System.draw`), counted from the duty that the run has reached
(`System.reached`), and on nothing else in the run. And a claim says that each of its situations
occurs, on a run with a reader and with something that is owed or to be protected (`GoesOn.Occurs`,
`LiveAgain.Occurs`, `Lasts.Occurs`), and where others can fail, also on a run that has gone past a
missed duty before the item is offered (`GoesOn.OccursPast`, `LiveAgain.OccursPast`). Only
`LiveAgain.Occurs` asks for reads that can be compared, which safety is about.

**What a reader has to check.** All this rests on the `System`, and no definition here can tell
whether it is an honest description of the protocol.
* `Rules` are what honest nodes do and what the world allows, and `broken` says that a signature was
  forged or a hash collided by a time. Neither looks at what was read: with the rule "all reads
  agree" every protocol is safe. And `broken` looks at nothing later than its time, or a signature
  forged on the last day would excuse all that was read before.
* `draw` holds nothing that nodes did, `reached` describes the schedule of the protocol, and a duty
  counts as missed only if it fell to a faulty node or to nobody who was awake.
* `shown` describes the run truthfully, above all in `occurs`, `time` and `honest`. If no moment
  occurred, or nobody were called honest, `NeverBack` would hold for nothing. `delay` is the bound
  that the network keeps. `ready` and `offered` do not depend on what the protocol did: if an item
  counted as offered only once it is in every ledger, `Live` would hold for nothing.
* A situation does not look at what was read, and not at what came after its end. A `healthy` run
  may have lost any message before `g`, and had any number of faults that the protocol says it can
  bear. An outage may lose any message between its two ends. For a run that is `healthy` only if at
  most one message was late, recovery says little. **And a situation goes on for as long as the
  network, the faults and the draw stay as it asks.** It sets no limit on time: were runs `sleepy`
  for their first 100 delays only, a protocol could stop for ever after that, and the situation
  would still occur. Two things each protocol claims, so a reader need not check them: a situation
  that holds until a time holds until every earlier one (`EndsEarlier`), and a run that is healthy
  from `g` is so from every later time (`StartsLater`).
* The luck until a duty looks at no later one.
* `Planted` says who made a block, and does not look at anything else that was read. Were it always
  true, `Shown.NoneInvented` would hold for nothing.
* `Convict` names a real offence of a positive share of the validators: a ledger with a `Convict`
  that always holds is accountable for nothing.

A protocol names its own recovery time (`Pace.heal`), and could name one that no run reaches. So a
claim about recovery also asks for `LiveAgain.Occurs` at every pace that it claims and from every
time `g`: such a run goes on after it has recovered. This does not say that the time is short. A
reader looks at the function itself.

A protocol also names its own luck, and could ask for a duty that a bad run never reaches. Nothing
is claimed about such a run, and another run with the same draw shows that the situation occurs. So
luck has to hold from a bound that `reached` never goes below, for the draws that the protocol
expects (`LiveAgain.from_start`). If a run that gets stuck before duty 1 reports 0, luck from 1 on
is not enough: the bound is 0, before the first duty. Then a stuck run counts as a failure.

**What `GoesOn` leaves open.** Its luck counts from the start of the run. So a protocol that claims
`GoesOn` and not `LiveAgain` may stop for ever once its luck has failed at every pace, however long
ago that was. `LiveAgain` excludes this, since a healthy run is healthy from every later time too:
luck then counts from there.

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
  /-- Cryptography failed in the run by this time. -/
  broken : Run → Int → Prop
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

/-- The situation holds until `t`, and cryptography does too. -/
def System.Until (S : System V L Item) (X : S.Run → Int → Prop) (r : S.Run) (t : Int) : Prop :=
  X r t ∧ ¬ S.broken r t

/-! ## The guarantees, one by one

Each is about a ledger `f` on a run `r`. A protocol claims those that fit it. A situation is given
by what the run must be like until a time `t`. -/

/-- **It goes on with whoever is awake.** In a run that is `sleepy` until `t` messages arrive in
time and enough of those awake are honest until then. An item is owed one message delay and the
latency after it was offered, if the draw was lucky until then. -/
def GoesOn (sleepy : S.Run → Int → Prop) (lucky : Luck S.Draw Idx) (p : Pace Idx) (r : S.Run)
    (f : V → Nat → L) : Prop :=
  ∀ t, S.Until sleepy r t → (S.shown r).Safe f 0 t ∧
    ∀ i, (S.shown r).Live f 0 t (S.delays r (p.latency i + 1)) fun t' =>
      lucky (S.draw r) i (S.reached r 0) (S.reached r t')

/-- **It is safe again after any disturbance.** What a run must be like to be `healthy` from `g`
until `t`, the protocol says. As a rule messages arrive in time and few nodes are faulty. -/
def SafeAgain (healthy : S.Run → (g : Int) → Int → Prop) (lucky : Luck S.Draw Idx) (p : Pace Idx)
    (r : S.Run) (f : V → Nat → L) : Prop :=
  ∀ i g t, S.Until (healthy · g ·) r t →
    lucky (S.draw r) i (S.reached r (p.started S r g)) (S.reached r (p.healed S r i g)) →
    (S.shown r).Safe f (p.healed S r i g) t

/-- **It is live again after any disturbance**: an item that is due at `t'` is in, if the draw was
lucky from the duty that the run had reached when messages arrived again, until the one that it has
reached at `t'`. -/
def LiveAgain (healthy : S.Run → (g : Int) → Int → Prop) (lucky : Luck S.Draw Idx) (p : Pace Idx)
    (r : S.Run) (f : V → Nat → L) : Prop :=
  ∀ i g t, S.Until (healthy · g ·) r t →
    (S.shown r).Live f (p.healed S r i g) t (S.delays r (p.latency i + 1)) fun t' =>
      lucky (S.draw r) i (S.reached r (p.started S r g)) (S.reached r t')

/-- With luck from the start of the schedule a protocol is live again, whatever `reached` is. -/
theorem LiveAgain.from_start {healthy : S.Run → (g : Int) → Int → Prop} {lucky : Luck S.Draw Idx}
    {p : Pace Idx} {r : S.Run} {f : V → Nat → L} (h : LiveAgain healthy lucky p r f) {i : Idx}
    {g t a : Int} (hg : S.Until (healthy · g ·) r t) (ha : a ≤ S.reached r (p.started S r g)) :
    (S.shown r).Live f (p.healed S r i g) t (S.delays r (p.latency i + 1))
      fun t' => lucky (S.draw r) i a (S.reached r t') :=
  fun x b t' hx ht hl hw => h i g t hg x b t' hx ht hl (lucky.part hw ha (Int.le_refl _))

/-- **It lasts through an outage.** Between `b₀` and `b₁` no message need arrive, and `T` is long
enough before `b₀`. After `b₁` all is well until `t`. What was read at `T` is in every ready read of
the ledger `later` from `recovery` delays after the outage until `t`. If the protocol does not serve
that one, it is in every ready read of this one: `later` has to name the right ledger. A protocol
whose stable and available ledgers differ can claim it for both. -/
def Lasts (later : Service) (outage : S.Run → (T b₀ b₁ : Int) → Int → Prop) (recovery : Nat)
    (r : S.Run) (f : V → Nat → L) : Prop :=
  ∀ T b₀ b₁ t, S.Until (outage · T b₀ b₁ ·) r t →
    (S.shown r).Kept f (((S.read later).map (· r)).getD f) T (b₁ + S.delays r recovery) t

/-- **It is never taken back**: an honest node's reads only grow. A conflict convicts validators,
between two reads or inside one. -/
structure NeverBack (Convict : S.Run → V → Nat → V → Nat → Prop) (r : S.Run) (f : V → Nat → L) :
    Prop where
  grows : ∀ t, (S.shown r).GrowsAmong (S.shown r).honest f 0 t
  accountable : (S.shown r).Accountable (Convict r) f
  proper : ∀ v i, (S.shown r).occurs i → (S.shown r).honest v ((S.shown r).time i) →
    (S.shown r).ledgers.proper (f v i) ∨ Convict r v i v i

/-! ## Claims about a protocol -/

/-- **The protocol has a ledger for service `s`.** Without this the definition below says nothing.
-/
def System.Serves (S : System V L Item) (s : Service) : Prop := (S.read s).isSome

/-- The ledger for service `s`, if the protocol has one, has the guarantee `G` on every run. -/
def System.Always (S : System V L Item) (s : Service) (G : S.Run → (V → Nat → L) → Prop) : Prop :=
  ∀ f, S.read s = some f → ∀ r, S.Rules r → G r (f r)

/-- **A situation may end earlier**: if it holds until a time, it holds until every earlier one. -/
def System.EndsEarlier (S : System V L Item) (X : S.Run → Int → Prop) : Prop :=
  ∀ r, S.Rules r → ∀ t t', X r t → t' ≤ t → X r t'

/-- **It may start later**: a run that is healthy from `g` is healthy from every later time. -/
def System.StartsLater (S : System V L Item) (healthy : S.Run → (g : Int) → Int → Prop) : Prop :=
  ∀ r, S.Rules r → ∀ g g' t, healthy r g t → g ≤ g' → healthy r g' t

/-! ## The situations occur

Without these a claim may be empty. Each asks for a run that follows the rules, in which
cryptography holds and something is at stake (`Shown.Owed`, `Shown.Compared`, `Shown.Protected`). -/

/-- The run `r` shows that a protocol goes on, with an item offered at `t` and due at `t'`. -/
structure GoesOn.Shows (S : System V L Item) (sleepy : S.Run → Int → Prop)
    (lucky : Luck S.Draw Idx) (p : Pace Idx) (f : S.Run → V → Nat → L) (i : Idx) (r : S.Run)
    (t t' : Int) : Prop where
  rules : S.Rules r
  isSleepy : S.Until sleepy r t'
  isLucky : lucky (S.draw r) i (S.reached r 0) (S.reached r t')
  offered : 0 ≤ t
  owed : (S.shown r).Owed (f r) t (S.delays r (p.latency i + 1)) t'

/-- **The run `r` shows that a protocol recovers**, with an item offered at `t` and due at `t'`. It
is healthy from `g` on. It was not healthy from any time so early that luck would have started to
count before `g`. So the disturbance lasted until `g`, and `g` is no time that the run could just as
well have started from. The item was offered after the run had recovered. -/
structure LiveAgain.Shows (S : System V L Item) (healthy : S.Run → (g : Int) → Int → Prop)
    (lucky : Luck S.Draw Idx) (p : Pace Idx) (f : S.Run → V → Nat → L) (i : Idx) (g : Int)
    (r : S.Run) (t t' : Int) : Prop where
  rules : S.Rules r
  isHealthy : S.Until (healthy · g ·) r t'
  disturbed : ∀ g', 0 ≤ g' → p.started S r g' < g → ¬ healthy r g' t'
  isLucky : lucky (S.draw r) i (S.reached r (p.started S r g)) (S.reached r t')
  offered : p.healed S r i g ≤ t
  owed : (S.shown r).Owed (f r) t (S.delays r (p.latency i + 1)) t'
  compared : (S.shown r).Compared (p.healed S r i g) t'

/-- **The run goes past a duty that was `missed`**, between two times: one that fell to a faulty
node, or to nobody who was awake. -/
def System.Passes (S : System V L Item) (missed : S.Draw → (duty : Int) → Prop) (r : S.Run)
    (a b : Int) : Prop :=
  ∃ d, S.reached r a ≤ d ∧ d < S.reached r b ∧ missed (S.draw r) d

/-- **A sleepy run occurs** that is lucky at pace `i`, with a new item owed. -/
def GoesOn.Occurs (S : System V L Item) (sleepy : S.Run → Int → Prop) (lucky : Luck S.Draw Idx)
    (p : Pace Idx) (s : Service) (i : Idx) : Prop :=
  ∃ f r t t', S.read s = some f ∧ Shows S sleepy lucky p f i r t t'

/-- **It occurs also when others fail**: the run is past a missed duty before the item is offered.
So the protocol went on after it, at least until the item was due. -/
def GoesOn.OccursPast (S : System V L Item) (sleepy : S.Run → Int → Prop) (lucky : Luck S.Draw Idx)
    (p : Pace Idx) (missed : S.Draw → Int → Prop) (s : Service) (i : Idx) : Prop :=
  ∃ f r t t', S.read s = some f ∧ Shows S sleepy lucky p f i r t t' ∧ S.Passes missed r 0 t

/-- **A run that recovers from a disturbance until `g` occurs**, lucky at pace `i`. -/
def LiveAgain.Occurs (S : System V L Item) (healthy : S.Run → (g : Int) → Int → Prop)
    (lucky : Luck S.Draw Idx) (p : Pace Idx) (s : Service) (i : Idx) (g : Int) : Prop :=
  ∃ f r t t', S.read s = some f ∧ Shows S healthy lucky p f i g r t t'

/-- **It occurs also when others fail**: after messages arrive again, and before the item is
offered, the run goes past a missed duty. -/
def LiveAgain.OccursPast (S : System V L Item) (healthy : S.Run → (g : Int) → Int → Prop)
    (lucky : Luck S.Draw Idx) (p : Pace Idx) (missed : S.Draw → Int → Prop) (s : Service)
    (i : Idx) (g : Int) : Prop :=
  ∃ f r t t', S.read s = some f ∧ Shows S healthy lucky p f i g r t t' ∧
    S.Passes missed r (p.started S r g) t

/-- **An outage occurs**, with a read to protect before it and a reader after it. It need not lose a
message. -/
def Lasts.Occurs (S : System V L Item) (outage : S.Run → (T b₀ b₁ : Int) → Int → Prop)
    (recovery : Nat) (s : Service) : Prop :=
  ∃ f r T b₀ b₁ t, S.read s = some f ∧ S.Rules r ∧ S.Until (outage · T b₀ b₁ ·) r t ∧ b₀ < b₁ ∧
    (S.shown r).Protected (f r) T (b₁ + S.delays r recovery) t

end Consensus.Layers
end
