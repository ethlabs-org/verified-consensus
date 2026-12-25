module
public import ConsensusLean.Spec.Model.Leaders
public import ConsensusLean.Spec.Model.Conditions
public import ConsensusLean.Spec.Problem.Properties
public import ConsensusLean.Spec.Problem.Regimes

@[expose] public section

/-! # What a correct protocol guarantees

Users read ledgers of transactions. A protocol serves up to three: *final*, *stable* and
*available*. The guarantees come in three groups, by what they assume:

* `AlwaysCorrect F txs α`: on every run, whatever the network, the participation and the number of
  faulty validators;
* `SleepyCorrect L K`: when the network is synchronous and enough of the validators that are awake
  are honest, and for stable reads through a bounded outage;
* `HealthyCorrect L K`: from some time after the network becomes synchronous, with few faulty
  validators and every honest one awake.

Each is stated on one run of the execution model, for every finite set of validators and every
environment. The rules of a run (`Run.StructuralValid`) assume neither signature unforgeability,
collision resistance nor network synchrony, and impose no upper bound on the number of faulty
validators. Engine events occur only at nodes honest at the event time. Two assumptions have no
failure case. The selection is admissible (`Run.SelValid`). And a node can tell exactly whether a
signer was selected for the role it signs in: it discards every object that contains a signature by
anyone else (`Run.accepts`). The two ways in which cryptography can fail, a forged signature
(`Run.Forgery`) and two items with one hash (`Run.HashCollision`), are named in the guarantees that
depend on them. `Occurs` (`Spec/Occurs`) says that the assumptions of the last two groups can be
met. -/

namespace Consensus

open Model Blocks

/-- What a protocol advertises: its numbers, and the leader pattern that each capability needs at
each index. A larger index usually asks less of the leaders and promises less. -/
structure Advert where
  Idx : Type
  idx_nonempty : Nonempty Idx
  params : Params Idx
  progress : Capability → Idx → Recurrence

variable {O : OutputSchema} {F : ProtocolFamily O}

/-! ## What the claims read of a run -/

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- What users read: every node's ledgers at every event cut. -/
def reads (rho : Run F E) : Trace V Tx O.Id :=
  ⟨rho.point, rho.events.length, rho.cutTime, rho.readIdx⟩

/-- Everything nodes saw while honest, up to time `d`. -/
def evidenceBy (rho : Run F E) (d : Time) : Set (protoOf F E).Object :=
  {o | ∃ v i, i ≤ rho.events.length ∧ rho.cutTime i ≤ d ∧ rho.point.HonestAt v (rho.cutTime i) ∧
    o ∈ rho.ViewIdx v i}

/-- The committee whose participation the regimes bound at `t`: the validators selected for the
role that the protocol names (`Protocol.participationRole`), or everybody if it names none. -/
def committee (rho : Run F E) (t : Time) : Finset V :=
  match (protoOf F E).participationRole t with
  | none => Finset.univ
  | some r => (rho.sel r).map rho.key.toEmbedding

/-- `n` message delays. -/
def delays (_ : Run F E) (n : Nat) : Time := (n : Time) * E.ΔAC

/-! ## Guarantees on every run -/

/-- Conflicting final reads convict `α·n` validators, from the two readers' own views. -/
def Accountable (α : ℚ) (rho : Run F E) (g : O.Id) : Prop :=
  (reads rho).AccountablySafe rho.ViewIdx rho.Slashable α g 0

/-- **What holds on every run**, for a given form of accountability. Each guarantee names the
cryptographic failure that lifts it.

`txs o` lists transactions that the object `o` itself contains or commits to. It may leave some out,
which only strengthens `noneInvented`, the one guarantee that uses it. Objects that `o` carries are
objects of their own, which the reader has seen too. **A reader has to check `txs`**, one function
per protocol: a transaction that it lists wrongly can be excused wrongly. For example, a function
that lists `[x]` for every object excuses `x` as soon as the reader has seen any object signed by a
validator that is faulty by the time of the read. -/
structure AlwaysRun (rho : Run F E) (txs : (protoOf F E).Object → List Tx)
    (accountable : O.Id → Prop) : Prop where
  /-- Final is a prefix of stable, and stable of available, in every honest read. -/
  nested : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → O.output c₁ = some g₁ → O.output c₂ = some g₂ →
    (reads rho).Nested g₁ g₂
  /-- An honest node's final output never rolls back. -/
  finalMonotone : ∀ g, O.output .final = some g → (reads rho).Monotone g 0
  /-- No honest read lists a transaction twice. -/
  noRepeats : ∀ c g, O.output c = some g → ∀ v i, i ≤ rho.events.length →
    rho.point.HonestAt v (rho.cutTime i) → (rho.readIdx g v i).Nodup
  /-- Nodes invent no transaction: whatever an honest node reads was submitted or relayed to some
  node by the time of the read, unless the reader has seen an object that lists it (`txs`) and is
  signed by a validator that is faulty by then. The node need not have used that object. A forgery
  or a collision anywhere in the run lifts this guarantee. -/
  noneInvented : (∀ c g, O.output c = some g → ∀ v i, i ≤ rho.events.length →
    rho.point.HonestAt v (rho.cutTime i) → ∀ x ∈ rho.readIdx g v i,
      (∃ u t, 0 ≤ t ∧ t ≤ rho.cutTime i ∧ x ∈ rho.inbox u t) ∨
      ∃ o ∈ rho.ViewIdx v i, x ∈ txs o ∧
        ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u) ∨
    rho.Forgery ∨ rho.HashCollision
  /-- Two conflicting final reads are accountable. -/
  finalAccountable : ∀ g, O.output .final = some g → accountable g ∨ rho.HashCollision
  /-- A validator honest at `d` is not convicted by what nodes saw while honest by `d`, unless its
  own signature was forged by then. -/
  nonFraming : ∀ v d, rho.point.HonestAt v d →
    ¬ rho.Slashable (evidenceBy rho d) v ∨ rho.Forged v d

variable (L : Leaders F) (K : Advert) (rho : Run F E)

/-- The leader pattern of `cap` at `i` recurs on `[a, b]`, its leaders honest and ready. -/
def LedOn (cap : Capability) (i : K.Idx) (a b : Time) : Prop :=
  PatternRecurrence rho.point rho.key (fun s => rho.sel (L.role (pubOf E) s)) (L.grid (pubOf E))
    (K.progress cap i) (delays rho K.params.catchUp) a b

/-- When readers are ready after GST `g`: `max g 0` plus the catch-up and one time unit. -/
def readyFrom (g : Time) : Time := max g 0 + delays rho K.params.catchUp + 1

/-- When the guarantees of `cap` at `i` start after GST `g`. -/
def healFrom (cap : Capability) (i : K.Idx) (g : Time) : Time :=
  max g 0 + delays rho (K.params.heal cap i)

/-! ## The regimes -/

/-- **Healthy from GST `g`**: synchrony from `g`; fewer than `β·n` validators compromised by the
horizon and every honest one awake from `g` on; slow messages delivered within `slowDelay` message
delays; and fewer than `βK` of every nonempty committee compromised by the horizon. -/
def Healthy (g : Time) : Prop :=
  rho.log.PSync rho.point g ∧ rho.point.HealthyOn K.params.β g rho.horizon ∧
    rho.log.SlowWithin rho.point (delays rho K.params.slowDelay) g ∧
    rho.point.CommitteeHealthyOn (committee rho) K.params.βK (max g 0) rho.horizon

/-- **Sleepy**: synchrony throughout; at every time the ready validators make up more than
fraction `θ` of the ready and the compromised ones (a majority at `θ = ½`), among all validators
and inside the committee unless it is empty. Validators compromised within the look-ahead count as
compromised already, not as ready. Nothing is owed for slow messages. -/
def Sleepy : Prop :=
  rho.log.PSync rho.point 0 ∧
    rho.point.SleepyIn (fun _ => Finset.univ) K.params.θ 0 (delays rho K.params.catchUp)
      (delays rho K.params.ahead) 0 rho.horizon ∧
    rho.point.SleepyIn (committee rho) K.params.θ 0 (delays rho K.params.catchUp)
      (delays rho K.params.committeeAhead) 0 rho.horizon

/-- **Outage on `[b₀, b₁)`, armed at `T`**: `T` is at least `lag` delays before `b₀` and the
outage lasts at most `budget` delays (`OutageTimes`). Every delivery deadline up to `b₀` is kept,
and from `b₁` on the network is synchronous again; a message or transaction whose deadline falls
after `b₀` is owed only by its deadline counted from `b₁` (`CommLog.OutageNet`). Participation is
sleepy throughout, among all validators and inside every nonempty committee selected in the last
`η` delays, with two changes: a validator is ready only after the longer catch-up `max (catch-up)
(η − 1)`, which covers that look-back, and everyone awake in the look-back who is not ready counts
against the threshold. Nothing is owed for slow messages. -/
def Outage (T b₀ b₁ : Time) : Prop :=
  let η := delays rho K.params.η
  let c := max (delays rho K.params.catchUp) (η - 1)
  OutageTimes K.params E.ΔAC T b₀ b₁ ∧ rho.log.OutageNet rho.point b₀ b₁ ∧
    rho.point.SleepyIn (fun _ => Finset.univ) K.params.θ η c (delays rho K.params.ahead) 0
      rho.horizon ∧
    ∀ δ, 0 ≤ δ → δ ≤ η →
      rho.point.SleepyIn (fun t => committee rho (max 0 (t - δ))) K.params.θ η c
        (delays rho K.params.committeeAhead) 0 rho.horizon

/-! ## Guarantees under the regimes -/

/-- **Sleepy guarantees**, at given sleepy and outage regimes. They are about the available and the
stable output. -/
structure SleepyRun (sleepy : Prop) (outage : Time → Time → Time → Prop) : Prop where
  /-- Ready readers agree and never roll back. -/
  sleepySafe : ∀ cap g, cap ≠ .final → O.output cap = some g → sleepy →
    (reads rho).ReadySafe (delays rho K.params.catchUp) g 0
  /-- If the leaders are honest often enough, transactions get in. -/
  sleepyLive : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i, sleepy →
    LedOn L K rho cap i 0 rho.horizon →
      (reads rho).TxLive (delays rho K.params.catchUp) g 0 (delays rho (K.params.latency cap i))
  /-- What a ready node read as stable at `T`, before the outage, is a prefix of every ready read
  of the available output (of the stable one if there is none) from the recovery point on. Nothing
  is claimed between the outage's start and that point. -/
  persists : ∀ g, O.output .stable = some g → ∀ T b₀ b₁, outage T b₀ b₁ →
    (reads rho).ProtectedReadyFrom (delays rho K.params.catchUp) g ((O.output .available).getD g)
      T (b₁ + delays rho K.params.recovery)

/-- **Healthy guarantees**, at a given healthy regime, if the leaders are honest often enough. -/
structure HealthyRun (healthy : Time → Prop) : Prop where
  /-- Transactions reach every output from the heal point on. -/
  healthyLive : ∀ cap g, O.output cap = some g → ∀ i gst, healthy gst →
    LedOn L K rho cap i (readyFrom K rho gst) rho.horizon →
      (reads rho).TxLive (delays rho K.params.catchUp) g (healFrom K rho cap i gst)
        (delays rho (K.params.latency cap i))
  /-- Ready readers of the available and stable outputs are safe from the heal point on, whatever
  happened before. -/
  healedSafe : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i gst, healthy gst →
    LedOn L K rho cap i (readyFrom K rho gst) (healFrom K rho cap i gst) →
      (reads rho).ReadySafe (delays rho K.params.catchUp) g (healFrom K rho cap i gst)

end Run

/-! ## Correctness -/

/-- **Always correct**, with accountable fraction `α`, for a protocol whose objects contain the
transactions `txs`. -/
def AlwaysCorrect (F : ProtocolFamily O) (txs : ∀ pub, (F pub).Object → List Tx) (α : ℚ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Run F E),
    rho.StructuralValid → AlwaysRun rho (txs (pubOf E)) (Accountable α rho)

/-- **Correct when sleepy**: the sleepy guarantees, or cryptography failed. -/
def SleepyCorrect (L : Leaders F) (K : Advert) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Run F E), rho.StructuralValid →
    SleepyRun L K rho (Sleepy K rho) (Outage K rho) ∨ rho.Forgery ∨ rho.HashCollision

/-- **Correct when healthy**: the healthy guarantees, or cryptography failed. -/
def HealthyCorrect (L : Leaders F) (K : Advert) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Run F E), rho.StructuralValid →
    HealthyRun L K rho (Healthy K rho) ∨ rho.Forgery ∨ rho.HashCollision

/-! ## A run cut short -/

/-- The run `rho` cut short at time `b`. -/
def Model.Run.upTo {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (rho : Run F E) (b : Time) :
    Run F E :=
  { rho with horizon := b, schedule := rho.schedule.filter fun e => decide (e.time ≤ b) }

/-- **A run cut short is a run**: the run up to time `b` follows the rules of a run, and at the end
of every time up to `b` every node reads the same in it. So if a signature is forged or a collision
is seen only after `b`, the guarantees can be applied to the shorter run, wherever their own
assumptions hold in it. The equality is about reads at the end of a time. It says nothing about
reads between the events of one time, about what nodes have seen, or about the regimes, and an event
at time `b` itself is not cut off. -/
def CutShort : Prop :=
  ∀ {O : OutputSchema} (F : ProtocolFamily O) (V : Type) [Fintype V] [DecidableEq V] (E : Env V)
    (rho : Run F E), rho.StructuralValid → ∀ b, 0 ≤ b → b ≤ rho.horizon →
      (rho.upTo b).StructuralValid ∧
        ∀ g v t, t ≤ b → (reads (rho.upTo b)).readAt g v t = (reads rho).readAt g v t

end Consensus

end
