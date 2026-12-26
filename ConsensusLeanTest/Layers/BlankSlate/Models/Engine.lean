module
public import ConsensusLeanTest.Layers.BlankSlate.Generic.Correct
public import ConsensusLean.Spec.Correct

@[expose] public section

/-! # Today's execution model, as a model of the generic layer

A run of the engine (`Model.Run`: nodes with states, signed objects, restarts, a schedule) is
reported as a behaviour, field by field, from today's definitions. Today's `Leaders` and `Advert`
become an advert of the generic layer: the leader patterns are its `chance`, the committee role is
its watched set, and the luck of a run is its environment, its keys and its selection.

`correct_iff` is the test that the generic statement is today's statement: for every protocol,
today's `AlwaysCorrect`, `SleepyCorrect` and `HealthyCorrect` together are `Correct` of this model,
for every finite set of validators. -/

namespace Consensus.Slate.Engine

open Consensus Consensus.Model

variable {O : OutputSchema} {V : Type} [Fintype V] [DecidableEq V]

/-- The luck of an engine run: its environment, who holds which key, and who was selected for each
signing role. -/
structure Luck (F : ProtocolFamily O) (V : Type) [Fintype V] where
  E : Env V
  key : Fin (Fintype.card V) ≃ V
  sel : (protoOf F E).Role → Finset (Fin (Fintype.card V))

variable {F : ProtocolFamily O}

/-- **What an engine run shows.** `txs` lists the transactions of an object (today's argument of
`AlwaysCorrect`). -/
def behaviour (txs : ∀ pub, (F pub).Object → List Tx) {E : Env V} (rho : Run F E) :
    Behaviour V Tx (Luck F V) where
  point := rho.point
  Msg := (protoOf F E).Object
  log := rho.log
  luck := ⟨E, rho.key, rho.sel⟩
  cuts := rho.events.length
  cutTime := rho.cutTime
  read c := (O.output c).map fun g => rho.readIdx g
  Item := (protoOf F E).Object
  view := rho.ViewIdx
  convicts := rho.Slashable
  signer := rho.signerOf
  lists := txs (pubOf E)
  forged := rho.Forged
  collision := rho.HashCollision

/-- **The engine with a protocol in it is a model.** Its possible runs are those that follow the
rules of a run (`StructuralValid`), in any environment. -/
def model (F : ProtocolFamily O) (V : Type) [Fintype V] [DecidableEq V]
    (txs : ∀ pub, (F pub).Object → List Tx) : Slate.Model V Tx (Luck F V) :=
  ⟨Σ E : Env V, Run F E, fun r => r.2.StructuralValid, fun r => behaviour txs r.2⟩

/-- The watched set: the validators selected for the committee role, or everybody. -/
def watched (L : Leaders F) (V : Type) [Fintype V] (x : Luck F V) (t : Time) : Finset V :=
  match L.committee (pubOf x.E) t with
  | none => Finset.univ
  | some r => (x.sel r).map x.key.toEmbedding

/-- The leader pattern of an output in a version recurs on `[a, e]`, its leaders honest and ready
(today's `LedOn`). -/
def led (L : Leaders F) (K : Consensus.Advert) (w : World V (Luck F V)) (c : Capability)
    (i : K.Idx) (a e : Time) : Prop :=
  Blocks.PatternRecurrence w.point w.luck.key (fun s => w.luck.sel (L.role (pubOf w.luck.E) s))
    (L.grid (pubOf w.luck.E)) (K.progress c i) (w.delays K.params.catchUp) a e

/-- Today's numbers for sleepy times. -/
def sleepyAd (L : Leaders F) (K : Consensus.Advert) (V : Type) [Fintype V] :
    SleepyAd V (Luck F V) K.Idx where
  θ := K.params.θ
  ahead := K.params.ahead
  aheadWatched := K.params.committeeAhead
  fair _ := True
  chance w c i := led L K w c i 0 w.point.horizon
  latency := K.params.latency

/-- Today's numbers for outages. -/
def outageAd (K : Consensus.Advert) : OutageAd :=
  ⟨K.params.lag, K.params.budget, K.params.η, K.params.recovery⟩

/-- Today's numbers for healthy times. -/
def healthyAd (L : Leaders F) (K : Consensus.Advert) (V : Type) [Fintype V] :
    HealthyAd V (Luck F V) K.Idx where
  β := K.params.β
  βWatched := K.params.βK
  slow := K.params.slowDelay
  chance := led L K
  heal := K.params.heal
  latency := K.params.latency

/-- **Today's leaders and advert, as an advert of the generic layer.** -/
def advert (L : Leaders F) (K : Consensus.Advert) (α : ℚ) (V : Type) [Fintype V] :
    Slate.Advert V (Luck F V) where
  Idx := K.Idx
  idx := K.idx_nonempty
  catchUp := K.params.catchUp
  watched := watched L V
  α := α
  tolerance := none
  sleepy := some (sleepyAd L K V)
  outage := some (outageAd K)
  healthy := some (healthyAd L K V)

end Consensus.Slate.Engine

end
