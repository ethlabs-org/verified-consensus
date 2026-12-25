module
public import ConsensusLean.Milestones.System
public import ConsensusLean.Spec.Model.Evidence

@[expose] public section

/-! # The execution model as a system

`sysOf O F V` is the `Consensus.System` of family `F` (with output schema `O`) and validators `V`:
its schema is `O`; its runs are pairs of an environment and a run in it; valid runs are valid
executions; reads are the protocol's output ledgers at event cuts; the communication log is the
run's log (`Run.log`: engine releases, deliveries and inboxes) with every object tagged with the
environment (`sysOf_log_faithful`); evidence is objects seen; conviction is slashability under the
protocol's rule; the excuse is an observed hash collision. -/

namespace Consensus.Model

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The runs that the proofs work on: the rules of a run, and no forged signature. The certified
statements state the two conditions themselves (`CleanAt` in `Spec/Occurs`). -/
structure Run.ExecutionValid {O : OutputSchema} {F : ProtocolFamily O} {E : Env V} (rho : Run F E) :
    Prop extends rho.StructuralValid where
  unforged : ¬ rho.Forgery

/-- A log over the objects of environment `E`, each tagged with `E`; a tagged
object is slow exactly when its object is (`L.slow`). -/
def tagLog {M : Env V → Type} (E : Env V) (L : CommLog V (M E)) : CommLog V (Σ E, M E) :=
  ⟨fun v m t => ∃ o, m = ⟨E, o⟩ ∧ L.sent v o t, fun v m t => ∃ o, m = ⟨E, o⟩ ∧ L.recv v o t,
    L.inbox, fun m => ∃ o, m = ⟨E, o⟩ ∧ L.slow o⟩

/-- The system of family `F`. Reducible by unfolding: `(sysOf O F V).schema`
is `O` by definition. -/
def sysOf (O : OutputSchema) (F : ProtocolFamily O) (V : Type) [Fintype V] [DecidableEq V] :
    Consensus.System V where
  schema := O
  Run := Σ E : Env V, Run F E
  trace r := ⟨r.2.point, r.2.events.length, r.2.cutTime, r.2.readIdx⟩
  Valid r := r.2.ExecutionValid
  Obs := Σ E : Env V, (protoOf F E).Object
  log r := tagLog r.1 r.2.log
  view r v i := {o | ∃ o' ∈ r.2.ViewIdx v i, o = ⟨r.1, o'⟩}
  convicts r A x := r.2.Slashable {o' | ⟨r.1, o'⟩ ∈ A} x
  Excuse r := r.2.HashCollision

/-- The external data of a compiled run: its PKI and its selection, fixed
before execution; admissible = the protocol's selection spec. Progress
requirements of a shape read only these and the environment point. -/
def sysExternal (O : OutputSchema) (F : ProtocolFamily O) (V : Type) [Fintype V] [DecidableEq V] :
    External (sysOf O F V) where
  Ext E := (Fin (Fintype.card V) ≃ V) × ((protoOf F E).Role → Finset (Fin (Fintype.card V)))
  ext r := (r.2.key, r.2.sel)
  Admits E e := (protoOf F E).SelAdmits e.2
  selected E x t := match (protoOf F E).participationRole t with
    | none => Finset.univ
    | some role => (x.2 role).map x.1.toEmbedding

end Consensus.Model

end
