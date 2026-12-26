module
public import ConsensusLeanTest.Layers.BlankSlate.Generic.Claims
public import Mathlib.Data.List.Infix

@[expose] public section

/-! # What a correct protocol is

A *model* is a set of runs with the behaviour of each. A protocol gives rise to models: one where
it is a few rules on votes, one where it is code on nodes. An *advert* is what a protocol promises:
which outputs, with which numbers, under which extra assumption about luck. `Correct M ad` is then a
fixed statement about the behaviours of `M`. The protocol has no say in what is claimed.

The guarantees come in groups, by what they assume, and a protocol advertises the groups it serves:

* `Always`: on every run;
* `WhenSleepy`: on a synchronous network, while the ready outweigh the rest;
* `ThroughOutage`: for the stable output, through a bounded outage;
* `WhenHealthy`: after the network has become synchronous, with few faults and everybody awake.

`Refines` links a detailed model to a simpler one, and `Refines.carry` moves any claim along it. -/

namespace Consensus.Slate

variable {V L X : Type}

/-! ## Ledgers -/

/-- A ledger: transactions in order, compared by prefix. -/
structure Ledger where
  txs : List Tx

instance : Preorder Ledger where
  le a c := a.txs <+: c.txs
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ := List.IsPrefix.trans

/-- What a user reads can list transactions. -/
class Shows (L : Type) where
  /-- The read lists the transaction. -/
  has : L → Tx → Prop

instance : Shows Ledger := ⟨fun l x => x ∈ l.txs⟩

/-! ## What a protocol advertises -/

/-- The promise for sleepy times. -/
structure SleepyAd (V X : Type) where
  /-- The ready weigh more than this fraction of the ready and the rest. -/
  θ : Frac
  /-- Faults that come within this time count already. -/
  ahead : Time
  /-- What the protocol needs of faults, sleep and luck besides the regime, also to be safe. -/
  fair : World V X → Prop
  /-- What progress of an output needs on top of that. -/
  chance : World V X → Output → Prop
  /-- A transaction is in within one delay and this many more. -/
  latency : Output → Nat

/-- The promise for outages. -/
structure OutageAd where
  /-- The read was made at least this long before the outage. -/
  lag : Nat
  /-- The outage lasts at most this long. -/
  budget : Nat
  /-- Who was awake in this window before a time, but is not ready, counts against the ready. -/
  back : Nat
  /-- The read is protected again from this long after the outage. -/
  recovery : Nat

/-- The promise for healthy times. -/
structure HealthyAd (V X : Type) where
  /-- Less than this fraction of all weight is faulty. -/
  β : Frac
  /-- Less than this fraction of the weight of each watched set is faulty. -/
  βWatched : Frac
  /-- The slow class of service delivers within this long. -/
  slow : Nat
  /-- What progress of an output needs of faults, sleep and luck in a window, besides the regime. -/
  chance : World V X → Output → Time → Time → Prop
  /-- The guarantees start this long after synchrony. -/
  heal : Output → Nat
  /-- A transaction is in within one delay and this many more. -/
  latency : Output → Nat

/-- **What a protocol advertises.** A reviewer reads these numbers, and the fields `fair` and
`chance`. Every duration is a number of message delays. -/
structure Advert (V X : Type) where
  /-- The outputs offered. -/
  offers : Output → Prop
  /-- A reader is ready after this long awake. -/
  catchUp : Nat
  /-- Sets of validators inside which participation is assumed too, by the luck of the run. -/
  watched : X → Time → Set (Set V)
  /-- Conflicting final reads prove this fraction of the weight faulty. -/
  α : Frac
  /-- Final reads agree outright while less than this fraction of the weight is faulty. -/
  tolerance : Option Frac
  sleepy : Option (SleepyAd V X)
  outage : Option OutageAd
  healthy : Option (HealthyAd V X)

/-! ## The regimes -/

section Regimes

variable (w : World V X) (ad : Advert V X)

/-- `n` message delays. -/
def World.delays (n : Nat) : Time := n * w.delay

/-- Ready, with the advertised catch-up. -/
def Advert.Ready (v : V) (t : Time) : Prop := w.Ready (w.delays ad.catchUp) v t

/-- **Sleepy**: synchrony throughout, and at every time the ready outweigh the rest, among all
validators and inside every watched set. -/
def Sleepy (s : SleepyAd V X) : Prop :=
  w.Sync 0 ∧ s.fair w ∧ ∀ t ≤ w.horizon, ∀ K, K = Set.univ ∨ K ∈ ad.watched w.luck t →
    w.Outweigh s.θ (w.delays ad.catchUp) (w.delays s.ahead) 0 K t

/-- **An outage on `[b₀, b₁)`, after a read at `T`**: within the lag and the budget, with synchrony
outside it. Participation is as when sleepy, with the longer catch-up `max catchUp back`, and with
everybody awake in the look-back counted. Sets watched in the look-back stay watched. -/
def Outage (s : SleepyAd V X) (o : OutageAd) (T b₀ b₁ : Time) : Prop :=
  T + w.delays o.lag ≤ b₀ ∧ b₀ ≤ b₁ ∧ b₁ ≤ b₀ + w.delays o.budget ∧ w.SyncBut b₀ b₁ ∧ s.fair w ∧
    ∀ t ≤ w.horizon, ∀ K,
      (K = Set.univ ∨ ∃ d ≤ w.delays o.back, K ∈ ad.watched w.luck (t - d)) →
        w.Outweigh s.θ (w.delays (max ad.catchUp o.back)) (w.delays s.ahead) (w.delays o.back) K
          t

/-- **Healthy from `g`**: synchrony from `g`, also in the slow class; everybody honest is awake; and
few are faulty, among all validators and inside every watched set. -/
def Healthy (h : HealthyAd V X) (g : Time) : Prop :=
  w.Sync g ∧ w.slowOnTime (w.delays h.slow) g ∧ w.AllAwake g ∧ w.FewFaulty h.β Set.univ w.horizon ∧
    ∀ t, g ≤ t → t ≤ w.horizon → ∀ K ∈ ad.watched w.luck t, w.FewFaulty h.βWatched K t

end Regimes

/-! ## The guarantees -/

section Guarantees

variable [Preorder L] (b : Behaviour V L X) (ad : Advert V X)

/-- **On every run.** -/
structure Always : Prop where
  /-- Final is a prefix of stable, and stable of available. -/
  nested : ∀ g₁ g₂, g₁.rank < g₂.rank → ad.offers g₁ → ad.offers g₂ → b.Nested g₁ g₂
  /-- A final read never rolls back. -/
  finalGrows : ad.offers .final → b.Grows b.Honest .final 0
  /-- Conflicting final reads are accountable, unless two items had one hash. -/
  accountable : ad.offers .final → b.Accountable ad.α .final ∨ b.collision
  /-- Final reads agree outright while few are faulty. -/
  finalSafe : ∀ β, ad.tolerance = some β → ad.offers .final →
    b.FewFaulty β Set.univ b.horizon → b.Agree b.Honest .final 0
  /-- Nobody is framed. -/
  noFraming : b.NoFraming

/-- **On every run, for ledgers.** -/
structure AlwaysTx (b : Behaviour V Ledger X) (ad : Advert V X) : Prop where
  /-- No read lists a transaction twice. -/
  noRepeats : ∀ g, ad.offers g → ∀ v i, i ≤ b.moments → b.Honest v (b.time i) →
    (b.read g v i).txs.Nodup
  /-- No transaction is invented: each one read was handed to somebody, or the reader has seen it in
  something that a faulty validator signed. Broken cryptography lifts this. -/
  noneInvented : (∀ g, ad.offers g → ∀ v i, i ≤ b.moments → b.Honest v (b.time i) →
    ∀ x ∈ (b.read g v i).txs, x ∈ b.entered (b.time i) ∨ x ∈ b.tainted v i) ∨
      b.forgery ∨ b.collision

variable [Shows L]

/-- A submitted transaction is read by every ready reader, from `D` after `max t start`. -/
def TxLive (g : Output) (start D : Time) : Prop :=
  b.Serves (fun x t => x ∈ b.submitted t) Shows.has (ad.Ready b.toWorld) g start D

/-- **When sleepy**, for the available and the stable output. -/
structure WhenSleepy (s : SleepyAd V X) : Prop where
  /-- Ready readers agree and never roll back. -/
  safe : ∀ g, g ≠ .final → ad.offers g → Sleepy b.toWorld ad s →
    b.Agree (ad.Ready b.toWorld) g 0 ∧ b.Grows (ad.Ready b.toWorld) g 0
  /-- With the advertised luck, transactions get in. -/
  live : ∀ g, g ≠ .final → ad.offers g → Sleepy b.toWorld ad s → s.chance b.toWorld g →
    TxLive b ad g 0 (b.delays (1 + s.latency g))

/-- **Through an outage**: what a ready reader read as stable before it is a prefix of every ready
read of the available output (of the stable one, if that is not offered) after the recovery. -/
def ThroughOutage (s : SleepyAd V X) (o : OutageAd) (dst : Output) : Prop :=
  ∀ T b₀ b₁, Outage b.toWorld ad s o T b₀ b₁ →
    b.Kept (ad.Ready b.toWorld) (ad.Ready b.toWorld) .stable dst T (b₁ + b.delays o.recovery)
      b.horizon

/-- **When healthy from `g`**, for every output, with the advertised luck. -/
structure WhenHealthy (h : HealthyAd V X) : Prop where
  /-- Transactions get in from the heal point on. -/
  live : ∀ g, ad.offers g → ∀ gst, Healthy b.toWorld ad h gst →
    h.chance b.toWorld g (gst + b.delays ad.catchUp) b.horizon →
      TxLive b ad g (gst + b.delays (h.heal g)) (b.delays (1 + h.latency g))
  /-- Ready readers of the available and the stable output agree from the heal point on, whatever
  happened before. -/
  healed : ∀ g, g ≠ .final → ad.offers g → ∀ gst, Healthy b.toWorld ad h gst →
    h.chance b.toWorld g (gst + b.delays ad.catchUp) (gst + b.delays (h.heal g)) →
      b.Agree (ad.Ready b.toWorld) g (gst + b.delays (h.heal g)) ∧
        b.Grows (ad.Ready b.toWorld) g (gst + b.delays (h.heal g))

end Guarantees

/-! ## Models and correctness -/

/-- **A model**: runs, which of them are possible, and the behaviour of each. -/
structure Model (V L X : Type) where
  Run : Type
  /-- The run follows the rules of the model and of the protocol in it. -/
  valid : Run → Prop
  /-- What the world and the users see of the run. -/
  shows : Run → Behaviour V L X

/-- The cryptography of the run failed. -/
def Behaviour.Broken (b : Behaviour V L X) : Prop := b.forgery ∨ b.collision

/-- **Correct**: every possible run keeps what is advertised, each group unless cryptography
failed. -/
structure Correct [Preorder L] [Shows L] (M : Model V L X) (ad : Advert V X) : Prop where
  always : ∀ r, M.valid r → Always (M.shows r) ad
  sleepy : ∀ s, ad.sleepy = some s → ∀ r, M.valid r →
    WhenSleepy (M.shows r) ad s ∨ (M.shows r).Broken
  outage : ∀ s o, ad.sleepy = some s → ad.outage = some o → ad.offers .stable →
    ∀ dst, (ad.offers .available → dst = .available) → (¬ ad.offers .available → dst = .stable) →
      ∀ r, M.valid r → ThroughOutage (M.shows r) ad s o dst ∨ (M.shows r).Broken
  healthy : ∀ h, ad.healthy = some h → ∀ r, M.valid r →
    WhenHealthy (M.shows r) ad h ∨ (M.shows r).Broken

/-- **The assumptions can be met**: for each group advertised there is a possible run in its
regime, with the luck that progress needs and sound cryptography. So no guarantee is empty. -/
structure Occurs (M : Model V L X) (ad : Advert V X) : Prop where
  sleepy : ∀ s, ad.sleepy = some s → ∀ g, ad.offers g → g ≠ .final → ∃ r, M.valid r ∧
    Sleepy (M.shows r).toWorld ad s ∧ s.chance (M.shows r).toWorld g ∧ ¬ (M.shows r).Broken
  outage : ∀ s o, ad.sleepy = some s → ad.outage = some o → ∃ r T b₀ b₁, M.valid r ∧ b₀ < b₁ ∧
    Outage (M.shows r).toWorld ad s o T b₀ b₁ ∧ ¬ (M.shows r).Broken
  healthy : ∀ h, ad.healthy = some h → ∀ g, ad.offers g → ∀ gst, ∃ r, M.valid r ∧
    Healthy (M.shows r).toWorld ad h gst ∧
      h.chance (M.shows r).toWorld g (gst + (M.shows r).delays ad.catchUp) (M.shows r).horizon ∧
      ¬ (M.shows r).Broken

/-! ## Links between models -/

variable {V' L' X' : Type}

/-- **`M` refines `N`**: seen through `view`, every possible run of `M` is one of `N`. -/
def Refines (M : Model V L X) (N : Model V' L' X')
    (view : Behaviour V L X → Behaviour V' L' X') : Prop :=
  ∀ r, M.valid r → ∃ r', N.valid r' ∧ N.shows r' = view (M.shows r)

/-- **A claim about the simpler model holds of the detailed one**, seen through the view. -/
theorem Refines.carry {M : Model V L X} {N : Model V' L' X'}
    {view : Behaviour V L X → Behaviour V' L' X'} (h : Refines M N view)
    {claim : Behaviour V' L' X' → Prop} (hN : ∀ r', N.valid r' → claim (N.shows r')) :
    ∀ r, M.valid r → claim (view (M.shows r)) := fun r hr =>
  let ⟨r', hv, he⟩ := h r hr
  he ▸ hN r' hv

end Consensus.Slate

end
