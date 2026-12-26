module
public import ConsensusLeanTest.Layers.Generic.Correct
public import ConsensusLean.Spec.Model.System

@[expose] public section

/-! # Today's execution model, for protocols whose duties have fixed times

A protocol that runs in today's execution model (`Spec/Model`) is a `System`. This file fixes what
users see of such a run, and the situations: the network, the faults and who is awake.

**This is not part of the generic layer.** It is made for protocols like Goldilocks and ePBS. The
schedule of duties is the clock (`reached`), all honest validators are awake in a healthy run, and
what an outage asks of the draw does not depend on when the outage is. Simplex and the longest chain
do not fit: iterations have no fixed times, and a longest chain recovers with some nodes asleep.
They state their claims with `Generic/Correct` directly, and so does this file.

The protocol gives numbers. What a situation also needs of the draw of duties, such as an honest
proposer now and then, is not fixed here, since not every such protocol has slots or committees. A
family of protocols gives it as a `Draw`, which sees who is honest, who is awake and who was drawn,
and nothing else: not what was submitted, sent or read. -/

namespace Consensus.Layers.Model

open Consensus.Model

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {Idx : Type}

/-- The service of today's `Capability`. -/
def cap : Service → Capability
  | .final => .final
  | .stable => .stable
  | .available => .available

/-- Transactions in order, compared by prefix. -/
def txs : Ledgers Ledger Tx := ⟨(· <+: ·), fun l x => x ∈ l, List.Nodup⟩

/-! ## What the draw of duties has to give -/

/-- What a condition on the draw may look at: who is faulty and who is awake, and who was drawn
for each role. -/
structure Drawn (F : ProtocolFamily O) (E : Env V) where
  point : EnvPoint V
  key : Fin (Fintype.card V) ≃ V
  sel : (protoOf F E).Role → Finset (Fin (Fintype.card V))

/-- The draw of a run: its faults, who is awake, and who was drawn. What was submitted is left
out. -/
def drawn (rho : Run F E) : Drawn F E :=
  ⟨{ rho.point with submit := fun _ _ => [] }, rho.key, rho.sel⟩

/-- **What a family of protocols needs of the draw**, in each situation, and to make progress. It
is stated for every set of validators and every environment. -/
structure Draw (F : ProtocolFamily O) (Idx : Type) where
  sleepy : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V}, Drawn F E → Prop
  outage : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V}, Drawn F E → Prop
  healthy : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V}, (g : Int) → Drawn F E → Prop
  lucky : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V},
    Idx → (a b : Int) → Drawn F E → Prop
  /-- Luck in a stretch of time is luck in every part of it. -/
  part : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {i a b a' b'} {d : Drawn F E},
    lucky i a b d → a ≤ a' → b' ≤ b → lucky i a' b' d

/-- No condition: for protocols in which everybody has the same duties. -/
def Draw.any (F : ProtocolFamily O) (Idx : Type) : Draw F Idx :=
  ⟨fun _ => True, fun _ => True, fun _ _ => True, fun _ _ _ _ => True, fun _ _ _ => trivial⟩

/-- The run cut short at time `t`. An event at `t` itself is not cut off. -/
def cutAt (rho : Run F E) (t : Int) : Run F E :=
  { rho with horizon := t, schedule := rho.schedule.filter fun e => decide (e.time ≤ t) }

/-- **The system of a protocol**, for readers that need `c` message delays to catch up. -/
def system (F : ProtocolFamily O) (E : Env V) (c : Nat) : System V Ledger Tx where
  Run := Run F E
  Rules rho := rho.StructuralValid
  broken rho t := (cutAt rho t).Forgery ∨ (cutAt rho t).HashCollision
  shown rho :=
    { ledgers := txs
      occurs := fun i => i ≤ rho.events.length
      time := rho.cutTime
      last := fun t => Nat.findGreatest (fun i => rho.cutTime i ≤ t) rho.events.length
      delay := E.ΔAC
      honest := rho.point.HonestAt
      ready := rho.point.Ready (c * E.ΔAC)
      offered := rho.point.SubmittedToSome }
  read s := (O.output (cap s)).map fun g (rho : Run F E) => rho.readIdx g
  Draw := Drawn F E
  draw := drawn
  reached _ t := t

/-- The ledger of a service, on a run. -/
theorem read_eq (c : Nat) (s : Service) : (system F E c).read s =
    (O.output (cap s)).map fun g (rho : Run F E) => rho.readIdx g := rfl

/-! ## The situations

Each is a condition on a whole run. It holds until time `t` if the run goes on until then and the
run cut short at `t` meets it (`Upto`).

**What a reader has to check for the `Draw` of a protocol.** Nothing here claims these three:
* A situation does not look at what comes after its end. From `Upto` this follows for the network
  and for what the conditions below say of faults and of who is awake. It does not follow for the
  draw: a run cut short still has the faults, those awake and those drawn of later times. So check
  that `Draw.sleepy`, `Draw.outage` and `Draw.healthy` look at nothing after the end of the run
  (`Drawn.point.horizon`).
* A situation that holds until `t` holds until every earlier time from 0 on (`System.EndsEarlier`).
  It does not follow from `Upto` alone. For all but the draw it is so, if `SleepyNumbers.share` is
  not negative. So check that the three conditions still hold in a run cut short.
* A run that is healthy from `g` is healthy from every later time (`System.StartsLater`). This has
  nothing to do with `Upto`. For all but the draw it is so. So check that `Draw.healthy g` implies
  `Draw.healthy g'` for `g ≤ g'`. -/

/-- The run goes on until `t`, and up to then it meets `P`. -/
def Upto (P : Run F E → Prop) (rho : Run F E) (t : Int) : Prop :=
  0 ≤ t ∧ t ≤ rho.horizon ∧ P (cutAt rho t)

variable (D : Draw F Idx)

/-- Who has to be awake in a sleepy run. -/
structure SleepyNumbers where
  /-- The ready must be more than this fraction of the ready and the faulty. -/
  share : ℚ
  /-- A node is ready once it was awake for this many message delays. -/
  catchUp : Nat
  /-- Who is faulty this many message delays later counts as faulty already. -/
  ahead : Nat

/-- **Sleepy**: messages arrive in time throughout, and enough of those awake are honest at every
time. -/
def Sleepy (n : SleepyNumbers) (rho : Run F E) : Prop :=
  rho.log.PSync rho.point 0 ∧
    (∀ t, 0 ≤ t → t ≤ rho.horizon →
      (rho.point.retain (rho.point.lookAhead (n.ahead * E.ΔAC) t)).ReadyAbove n.share
        (n.catchUp * E.ΔAC) t) ∧
    D.sleepy (drawn rho)

/-- What a healthy run allows. -/
structure HealthyNumbers where
  /-- Less than this fraction of the validators is faulty. -/
  faulty : ℚ
  /-- Messages that the protocol marks as slow arrive within this many message delays. -/
  slow : Nat

/-- **Healthy from `g` on**: messages arrive in time from `g` on, few validators are faulty by the
end, and every honest one is awake. -/
def Healthy (n : HealthyNumbers) (rho : Run F E) (g : Int) : Prop :=
  rho.log.PSync rho.point g ∧
    ((rho.point.faultCount rho.horizon : ℚ) < n.faulty * Fintype.card V ∧
      ∀ v t, max g 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true) ∧
    rho.log.SlowWithin rho.point (n.slow * E.ΔAC) g ∧ D.healthy g (drawn rho)

/-- What a protocol with a stable ledger withstands, in message delays. -/
structure OutageNumbers where
  /-- What was read this long before an outage is protected. -/
  lag : Nat
  /-- The longest outage. -/
  budget : Nat
  /-- Who was awake this long ago, and is not ready now, counts against the honest. -/
  lookBack : Nat

/-- **An outage from `b₀` to `b₁`**: messages due by `b₀` arrive in time, and later ones from `b₁`
on. Participation is sleepy throughout, with the look-back. -/
def Outage (a : SleepyNumbers) (n : OutageNumbers) (rho : Run F E) (T b₀ b₁ : Int) : Prop :=
  (0 ≤ T ∧ T + n.lag * E.ΔAC ≤ b₀ ∧ b₀ ≤ b₁ ∧ b₁ ≤ b₀ + n.budget * E.ΔAC) ∧
    rho.log.OutageNet rho.point b₀ b₁ ∧
    (∀ t, 0 ≤ t → t ≤ rho.horizon →
      (rho.point.retain (rho.point.lookAhead (a.ahead * E.ΔAC) t)).EtaReadyAbove a.share
        (n.lookBack * E.ΔAC) (max (a.catchUp * E.ΔAC) (n.lookBack * E.ΔAC - 1)) t) ∧
    D.outage (drawn rho)

/-- The draw allows progress. -/
def lucky : Luck (Drawn F E) Idx := ⟨fun d i a b => D.lucky i a b d, D.part⟩

/-! ## Guarantees that need messages and keys to be stated -/

/-- **What two readers have seen convicts `α` of all validators**, or two items were seen with one
hash. -/
def Convict (α : ℚ) (rho : Run F E) (u : V) (i : Nat) (v : V) (j : Nat) : Prop :=
  (∃ A : Finset V, (∀ x ∈ A, rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j) x) ∧
    (Fintype.card V : ℚ) * α ≤ A.card) ∨ rho.HashCollision

/-- **Nodes invent no transaction**: what an honest node reads was given to some node, or is listed
by an object that a faulty validator signed and the reader has seen. `list` says which transactions
an object lists; a reader of the claims checks it. -/
def NoneInvented (list : (protoOf F E).Object → List Tx) (rho : Run F E) : Prop :=
  (∀ s g, O.output (cap s) = some g → ∀ v i, i ≤ rho.events.length →
    rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
    (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
      ∃ o ∈ rho.ViewIdx v i, x ∈ list o ∧
        ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u) ∨
    rho.Forgery ∨ rho.HashCollision

/-- **Nobody is framed**: what honest nodes have seen by time `d` convicts no validator that is
honest at `d`, unless its signature was forged. -/
def NobodyFramed (rho : Run F E) : Prop :=
  ∀ v d, rho.point.HonestAt v d →
    ¬ rho.Slashable {o | ∃ u i, i ≤ rho.events.length ∧ rho.cutTime i ≤ d ∧
      rho.point.HonestAt u (rho.cutTime i) ∧ o ∈ rho.ViewIdx u i} v ∨ rho.Forged v d

/-! ## The three ledgers of Ethereum -/

/-- The numbers of a protocol with all three ledgers. -/
structure Numbers where
  sleepy : SleepyNumbers
  healthy : HealthyNumbers
  outage : OutageNumbers
  /-- What was stable is back this many message delays after an outage. -/
  recovery : Nat
  /-- A conflict of final ledgers convicts this fraction of the validators. -/
  convicted : ℚ

/-- **The situations** in which the guarantees are given, and what convicts. They are fixed below
for a fixed validator set, and in `ModelChanging` for one that changes. A protocol chooses neither:
it gives numbers, and a `Draw`. -/
structure Situations (F : ProtocolFamily O) (E : Env V) where
  sleepy : Service → Run F E → Prop
  healthy : Service → (g : Int) → Run F E → Prop
  outage : (T b₀ b₁ : Int) → Run F E → Prop
  convict : Run F E → V → Nat → V → Nat → Prop

/-- **The ledgers fit together**, on every run: each is below the next one that the protocol serves
(final, stable, available), and none lists an item twice. A protocol with one ledger has nothing to
claim here. -/
structure Fit {L Item : Type} (S : System V L Item) : Prop where
  nested : ∀ c c' f g, (c = .final ∧ c' ≠ .final ∨ c = .stable ∧ c' = .available) →
    S.read c = some f → S.read c' = some g → ∀ r, S.Rules r → (S.shown r).Nested (f r) (g r)
  proper : ∀ c f, S.read c = some f → ∀ r, S.Rules r → ∀ v i, (S.shown r).occurs i →
    (S.shown r).honest v ((S.shown r).time i) → (S.shown r).ledgers.proper (f r v i)

/-- **A protocol with an available, a stable and a final ledger keeps its guarantees** in the
situations `X`. For each ledger, `D` says what progress needs of the draw and `p` how fast it is.
Readers need `c` message delays to catch up. `list` says which transactions an object lists. A
protocol with other ledgers claims other lines. -/
structure Keeps (X : Situations F E) (D : Service → Draw F Idx) (p : Service → Pace Idx)
    (c recovery : Nat) (list : (protoOf F E).Object → List Tx) : Prop where
  goesOn : ∀ s, s ≠ .final → (system F E c).Always s
    (GoesOn (Upto (X.sleepy s)) (lucky (D s)) (p s))
  safeAgain : ∀ s, s ≠ .final → (system F E c).Always s
    (SafeAgain (fun rho g => Upto (X.healthy s g) rho) (lucky (D s)) (p s))
  liveAgain : ∀ s, (system F E c).Always s
    (LiveAgain (fun rho g => Upto (X.healthy s g) rho) (lucky (D s)) (p s))
  lasts : (system F E c).Always .stable
    (Lasts .available (fun rho T b₀ b₁ => Upto (X.outage T b₀ b₁) rho) recovery)
  neverBack : (system F E c).Always .final (NeverBack X.convict)
  fit : Fit (system F E c)
  noneInvented : ∀ rho : Run F E, rho.StructuralValid → NoneInvented list rho
  nobodyFramed : ∀ rho : Run F E, rho.StructuralValid → NobodyFramed rho

/-- The situations of a protocol with a fixed validator set. -/
def fixed (D : Service → Draw F Idx) (n : Numbers) (E : Env V) : Situations F E :=
  ⟨fun s => Sleepy (D s) n.sleepy, fun s g rho => Healthy (D s) n.healthy rho g,
    fun T b₀ b₁ rho => Outage (D .stable) n.sleepy n.outage rho T b₀ b₁, Convict n.convicted⟩

/-- **A protocol with a fixed validator set is correct.** -/
def Correct (F : ProtocolFamily O) (D : Service → Draw F Idx) (p : Service → Pace Idx)
    (n : Numbers) (list : ∀ pub, (F pub).Object → List Tx) (E : Env V) : Prop :=
  Keeps (fixed D n E) D p n.sleepy.catchUp n.recovery (list _)

end Consensus.Layers.Model
end
