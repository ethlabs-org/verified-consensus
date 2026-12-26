module
public import ConsensusLeanTest.Layers.BlankSlate.Generic.Behaviour

@[expose] public section

/-! # What a correct protocol is

A *model* is a set of runs with the behaviour of each. A protocol gives rise to models: one where
it is a few rules on votes, one where it is code on nodes. An *advert* is what a protocol promises:
numbers, and what it needs of luck. `Correct M ad` is then a fixed statement about the behaviours of
`M`. The protocol has no say in what is claimed.

The guarantees are today's (`Spec/Correct`), in the same groups, by what they assume:

* `Always`, `AlwaysTx`: on every run;
* `WhenSleepy`: on a synchronous network, while the ready outnumber the rest;
* `ThroughOutage`: for the stable output, through a bounded outage;
* `WhenHealthy`: after the network has become synchronous, with few faults and everybody awake.

What differs from today: there is no slot grid, proposer role or committee role. Progress assumes
`chance`, and participation is watched inside the sets `watched`, both read off the luck of the
run. A protocol advertises only the groups it serves. `Refines` links a detailed model to a simpler
one. -/

namespace Consensus.Slate

open Consensus

universe u u'

variable {V α X : Type}

/-! ## What a protocol advertises -/

/-- The promise for sleepy times. `Idx` numbers the versions of progress that are advertised. -/
structure SleepyAd (V X Idx : Type) where
  /-- The ready are more than this fraction of the ready and the faulty. -/
  θ : ℚ
  /-- Faults that come within this many delays count already, among all validators. -/
  ahead : Nat
  /-- The same, inside the watched set. -/
  aheadWatched : Nat
  /-- What the protocol needs of faults, sleep and luck besides the regime, also to be safe. -/
  fair : World V X → Prop
  /-- What progress of an output needs on top of that, in each version. -/
  chance : World V X → Capability → Idx → Prop
  /-- A transaction is in within one delay and this many more. -/
  latency : Capability → Idx → Nat

/-- The promise for outages. -/
structure OutageAd where
  /-- The read was made at least this many delays before the outage. -/
  lag : Nat
  /-- The outage lasts at most this long. -/
  budget : Nat
  /-- Who was awake in this window before a time, but is not ready, counts against the ready. -/
  back : Nat
  /-- The read is protected again from this long after the outage. -/
  recovery : Nat

/-- The promise for healthy times. -/
structure HealthyAd (V X Idx : Type) where
  /-- Fewer than this fraction of all validators are faulty. -/
  β : ℚ
  /-- Fewer than this fraction of each watched set are faulty. -/
  βWatched : ℚ
  /-- The slow class of messages arrives within this many delays. -/
  slow : Nat
  /-- What progress of an output needs of faults, sleep and luck in a window, besides the regime. -/
  chance : World V X → Capability → Idx → Time → Time → Prop
  /-- The guarantees start this many delays after synchrony. -/
  heal : Capability → Idx → Nat
  /-- A transaction is in within one delay and this many more. -/
  latency : Capability → Idx → Nat

/-- **What a protocol advertises.** A reviewer reads these numbers, and the fields `fair` and
`chance`. Every duration is a number of message delays. -/
structure Advert (V X : Type) : Type 1 where
  /-- The versions of progress: a later one usually asks less of luck and promises less. -/
  Idx : Type
  idx : Nonempty Idx
  /-- A reader is ready after this long awake, and one time unit. -/
  catchUp : Nat
  /-- The set of validators inside which participation is assumed too, at each time, by the luck
  of the run. Everybody: no such set. An empty set is skipped. -/
  watched : X → Time → Finset V
  /-- Conflicting final reads prove this fraction of the validators faulty. -/
  α : ℚ
  /-- Final reads agree outright while fewer than this fraction of the validators are faulty. -/
  tolerance : Option ℚ
  sleepy : Option (SleepyAd V X Idx)
  outage : Option OutageAd
  healthy : Option (HealthyAd V X Idx)

/-! ## The regimes -/

section Regimes

variable [Fintype V] [DecidableEq V] (w : World V X) (ad : Advert V X)

/-- **Sleepy**: synchrony throughout; at every time the ready are more than fraction `θ` of the
ready and the faulty, among all validators and inside the watched set; and the run is fair. -/
def Sleepy (s : SleepyAd V X ad.Idx) : Prop :=
  w.log.PSync w.point 0 ∧
    w.point.SleepyOn s.θ (w.delays ad.catchUp) (w.delays s.ahead) 0 w.point.horizon ∧
    w.point.CommitteeSleepyOn (ad.watched w.luck) s.θ 0 (w.delays ad.catchUp)
      (w.delays s.aheadWatched) 0 w.point.horizon ∧
    s.fair w

/-- **An outage on `[b₀, b₁)`, after a read at `T`**: within the lag and the budget, with synchrony
outside it. Participation is as when sleepy, with two changes: a validator is ready only after the
longer catch-up `max catchUp (back − 1)`, and everybody awake in the look-back who is not ready
counts against the ready. Sets watched in the look-back stay watched. -/
def Outage (s : SleepyAd V X ad.Idx) (o : OutageAd) (T b₀ b₁ : Time) : Prop :=
  let η := w.delays o.back
  let c := max (w.delays ad.catchUp) (η - 1)
  (0 ≤ T ∧ T + w.delays o.lag ≤ b₀ ∧ b₀ ≤ b₁ ∧ b₁ ≤ b₀ + w.delays o.budget) ∧
    w.log.OutageNet w.point b₀ b₁ ∧
    w.point.EtaSleepyOn s.θ η c (w.delays s.ahead) 0 w.point.horizon ∧
    (∀ δ, 0 ≤ δ → δ ≤ η →
      w.point.CommitteeSleepyOn (fun t => ad.watched w.luck (max 0 (t - δ))) s.θ η c
        (w.delays s.aheadWatched) 0 w.point.horizon) ∧
    s.fair w

/-- **Healthy from `g`**: synchrony from `g`, also for slow messages; every honest validator awake;
and few faulty, among all validators and inside the watched set. -/
def Healthy (h : HealthyAd V X ad.Idx) (g : Time) : Prop :=
  w.log.PSync w.point g ∧ w.point.HealthyOn h.β g w.point.horizon ∧
    w.log.SlowWithin w.point (w.delays h.slow) g ∧
    w.point.CommitteeHealthyOn (ad.watched w.luck) h.βWatched (max g 0) w.point.horizon

/-- When readers are ready after synchrony from `g`. -/
def readyFrom (g : Time) : Time := max g 0 + w.delays ad.catchUp + 1

/-- When the guarantees of an output start after synchrony from `g`, in a version. -/
def healFrom (h : HealthyAd V X ad.Idx) (c : Capability) (i : ad.Idx) (g : Time) : Time :=
  max g 0 + w.delays (h.heal c i)

end Regimes

/-! ## The guarantees -/

section Guarantees

variable [Fintype V] [DecidableEq V]

/-- **On every run.** -/
structure Always (b : Behaviour V α X) (ad : Advert V X) : Prop where
  /-- Final is a prefix of stable, and stable of available, in every honest read. -/
  nested : ∀ c₁ c₂ rd₁ rd₂, c₁.rank < c₂.rank → b.read c₁ = some rd₁ → b.read c₂ = some rd₂ →
    (b.trace2 rd₁ rd₂).Nested true false
  /-- An honest final read never rolls back. -/
  finalGrows : ∀ rd, b.read .final = some rd → (b.trace rd).Monotone () 0
  /-- Two conflicting final reads together prove fraction `α` faulty, unless two items had one
  hash. The evidence is what the two readers have seen, taken together. -/
  accountable : ∀ rd, b.read .final = some rd →
    (b.trace rd).AccountablySafe b.view b.convicts ad.α () 0 ∨ b.collision
  /-- Final reads agree outright while few are faulty. -/
  finalSafe : ∀ β rd, ad.tolerance = some β → b.read .final = some rd →
    (b.point.faultCount b.point.horizon : ℚ) < β * Fintype.card V →
      (b.trace rd).AgreeAmong (fun v t => b.point.HonestAt v t) () 0
  /-- A validator honest at `d` is not proved faulty by all that validators saw while honest by
  `d`, unless its signature was forged by then. -/
  noFraming : ∀ v d, b.point.HonestAt v d → ¬ b.convicts (b.evidenceBy d) v ∨ b.forged v d

/-- **On every run, for transactions.** -/
structure AlwaysTx (b : Behaviour V Tx X) : Prop where
  /-- No honest read lists a transaction twice. -/
  noRepeats : ∀ c rd, b.read c = some rd → ∀ v i, i ≤ b.cuts →
    b.point.HonestAt v (b.cutTime i) → (rd v i).Nodup
  /-- No transaction is invented: each one read was handed to somebody by then, or the reader has
  seen an item that lists it and that a validator faulty by then signed. Broken cryptography lifts
  this. -/
  noneInvented : (∀ c rd, b.read c = some rd → ∀ v i, i ≤ b.cuts →
    b.point.HonestAt v (b.cutTime i) → ∀ x ∈ rd v i,
      (∃ u t, 0 ≤ t ∧ t ≤ b.cutTime i ∧ x ∈ b.log.inbox u t) ∨
      ∃ o ∈ b.view v i, x ∈ b.lists o ∧
        ∃ u ∈ b.point.faultyAt (b.cutTime i), b.signer o = some u) ∨
    b.forgery ∨ b.collision

variable (b : Behaviour V Tx X) (ad : Advert V X)

/-- **When sleepy**, for the available and the stable output. -/
structure WhenSleepy (s : SleepyAd V X ad.Idx) : Prop where
  /-- Ready readers agree and never roll back. -/
  safe : ∀ c rd, c ≠ .final → b.read c = some rd → Sleepy b.toWorld ad s →
    (b.trace rd).ReadySafe (b.delays ad.catchUp) () 0
  /-- With the advertised luck, transactions get in. -/
  live : ∀ c rd, c ≠ .final → b.read c = some rd → ∀ i, Sleepy b.toWorld ad s →
    s.chance b.toWorld c i →
      (b.trace rd).TxLive (b.delays ad.catchUp) () 0 (b.delays (s.latency c i))

/-- **Through an outage**: what a ready reader read as stable at `T` is a prefix of every ready
read of the available output (of the stable one, if that is not offered) from the recovery on. -/
def ThroughOutage (s : SleepyAd V X ad.Idx) (o : OutageAd) : Prop :=
  ∀ rd, b.read .stable = some rd → ∀ T b₀ b₁, Outage b.toWorld ad s o T b₀ b₁ →
    (b.trace2 rd ((b.read .available).getD rd)).ProtectedReadyFrom (b.delays ad.catchUp) true false
      T (b₁ + b.delays o.recovery)

/-- **When healthy**, for every output, with the advertised luck. -/
structure WhenHealthy (h : HealthyAd V X ad.Idx) : Prop where
  /-- Transactions get in from the heal point on. -/
  live : ∀ c rd, b.read c = some rd → ∀ i gst, Healthy b.toWorld ad h gst →
    h.chance b.toWorld c i (readyFrom b.toWorld ad gst) b.point.horizon →
      (b.trace rd).TxLive (b.delays ad.catchUp) () (healFrom b.toWorld ad h c i gst)
        (b.delays (h.latency c i))
  /-- Ready readers of the available and the stable output are safe from the heal point on,
  whatever happened before. -/
  healed : ∀ c rd, c ≠ .final → b.read c = some rd → ∀ i gst, Healthy b.toWorld ad h gst →
    h.chance b.toWorld c i (readyFrom b.toWorld ad gst) (healFrom b.toWorld ad h c i gst) →
      (b.trace rd).ReadySafe (b.delays ad.catchUp) () (healFrom b.toWorld ad h c i gst)

end Guarantees

/-! ## Models and correctness -/

/-- **A model**: runs, which of them are possible, and the behaviour of each. -/
structure Model (V α X : Type) : Type (max 1 (u + 1)) where
  Run : Type u
  /-- The run follows the rules of the model. A protocol does not choose them. -/
  valid : Run → Prop
  /-- What the world and the users see of the run. -/
  shows : Run → Behaviour V α X

/-- **Correct**: every possible run keeps what is advertised, the last three groups unless
cryptography failed. -/
structure Correct [Fintype V] [DecidableEq V] (M : Model.{u} V Tx X) (ad : Advert V X) : Prop where
  always : ∀ r, M.valid r → Always (M.shows r) ad
  alwaysTx : ∀ r, M.valid r → AlwaysTx (M.shows r)
  sleepy : ∀ s, ad.sleepy = some s → ∀ r, M.valid r →
    WhenSleepy (M.shows r) ad s ∨ (M.shows r).forgery ∨ (M.shows r).collision
  outage : ∀ s o, ad.sleepy = some s → ad.outage = some o → ∀ r, M.valid r →
    ThroughOutage (M.shows r) ad s o ∨ (M.shows r).forgery ∨ (M.shows r).collision
  healthy : ∀ h, ad.healthy = some h → ∀ r, M.valid r →
    WhenHealthy (M.shows r) ad h ∨ (M.shows r).forgery ∨ (M.shows r).collision

/-! ## Links between models -/

variable {V' α' X' : Type}

/-- **`M` refines `N`**: seen through `view`, every possible run of `M` is one of `N`. -/
def Refines (M : Model.{u} V α X) (N : Model.{u'} V' α' X')
    (view : Behaviour V α X → Behaviour V' α' X') : Prop :=
  ∀ r, M.valid r → ∃ r', N.valid r' ∧ N.shows r' = view (M.shows r)

/-- **A claim about the simpler model holds of the detailed one**, seen through the view. -/
theorem Refines.carry {M : Model.{u} V α X} {N : Model.{u'} V' α' X'}
    {view : Behaviour V α X → Behaviour V' α' X'} (h : Refines M N view)
    {claim : Behaviour V' α' X' → Prop} (hN : ∀ r', N.valid r' → claim (N.shows r')) :
    ∀ r, M.valid r → claim (view (M.shows r)) := fun r hr =>
  let ⟨r', hv, he⟩ := h r hr
  he ▸ hN r' hv

end Consensus.Slate

end
