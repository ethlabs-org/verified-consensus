module
public import ConsensusLeanTest.Layers.BlankSlate.Generic.Correct
public import ConsensusLean.Spec.Correct

@[expose] public section

/-! # Today's execution model, as a model of the generic layer

The answer to "can today's `Protocol` meet the same statement as a paper-level protocol". A run of
the engine (`Model.Run`: nodes with states, signed objects, restarts, a schedule) is reported as a
behaviour, field by field, from today's definitions. Nothing is lost for a reader of ledgers: reads
are taken at every event cut, the network conditions are today's `Delivers` and `SlowWithin`, and
the luck of a run is its selection, so that a family can speak of proposers and committees. -/

namespace Consensus.Slate.Engine

open Consensus Consensus.Model

variable {O : OutputSchema} {V : Type} [Fintype V] [DecidableEq V]

/-- The luck of an engine run: who was selected for each signing role. -/
abbrev Luck (F : ProtocolFamily O) (E : Env V) := (protoOf F E).Role → Set V

/-- The output identifier that serves an output. -/
def capability : Slate.Output → Capability
  | .final => .final
  | .stable => .stable
  | .available => .available

/-- **What an engine run shows.** `txs` lists the transactions of an object (today's argument of
`AlwaysCorrect`). An output that the schema does not provide reads as the empty ledger. -/
def behaviour (F : ProtocolFamily O) {E : Env V} (txs : (protoOf F E).Object → List Tx)
    (rho : Run F E) : Behaviour V Ledger (Luck F E) where
  faulty t := ↑(rho.faultyAt t)
  awake t := {v | E.awake v t = true}
  weight _ _ := 1
  delay := E.ΔAC.toNat
  onTime due b := rho.log.Delivers rho.point (fun a => (due a.toNat : Int) - 1) b
  slowOnTime D g := rho.log.SlowWithin rho.point D g
  horizon := rho.horizon.toNat
  submitted t := {x | rho.point.SubmittedToSome x t}
  entered t := {x | ∃ u τ, 0 ≤ τ ∧ τ ≤ (t : Int) ∧ x ∈ rho.inbox u τ}
  forged v t := rho.Forged v t
  collision := rho.HashCollision
  luck r := ↑((rho.sel r).map rho.key.toEmbedding)
  moments := rho.events.length
  time i := (rho.cutTime i).toNat
  read g v i := ⟨match O.output (capability g) with
    | some id => rho.readIdx id v i
    | none => []⟩
  blamed v i := {x | rho.Slashable (rho.ViewIdx v i) x}
  tainted v i := {x | ∃ o ∈ rho.ViewIdx v i, x ∈ txs o ∧
    ∃ u ∈ rho.faultyAt (rho.cutTime i), rho.signerOf o = some u}

/-- **The engine with a protocol in it is a model.** Its possible runs are those that follow the
rules of a run (`StructuralValid`), which the protocol does not choose. -/
def model (F : ProtocolFamily O) (E : Env V) (txs : (protoOf F E).Object → List Tx) :
    Slate.Model V Ledger (Luck F E) :=
  ⟨Run F E, fun rho => rho.StructuralValid, behaviour F txs⟩

end Consensus.Slate.Engine

end
