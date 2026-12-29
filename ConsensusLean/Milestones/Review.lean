module
public import ConsensusLean.Milestones.Shape.Obligations
public import ConsensusLean.Milestones.Active
public import ConsensusLean.Milestones.Served

@[expose] public section

/-! # The review statements

Four generic statements about chain shapes and the execution model, as `Prop` definitions; no
theorem lives here. They are proved, not certified: no statement of `Challenge.lean` reads them, and
the comparator does not check them. Each body is exactly the type of an existing theorem (binder for
binder), and `Solution.lean` proves each one by that theorem. `ConsensusLeanTest/ReviewAxioms.lean`
checks that each definition's body is alpha-equal to its theorem's type, and pins the axioms.

`ObligationsSufficient` is the main one: a chain shape that meets its obligations is a correct
protocol. `RegimesRealizable`, `LogFaithful` and `HeldIffServed` are secondary statements that
`CorrectProtocol` does not imply. -/

namespace Consensus.Review

open Consensus.Shape Consensus.Model Consensus.Blocks

/-- **The review statement (L2 ⇒ L0).** Every shape instance that meets its obligations is a correct
protocol (L0 `CorrectProtocol`) for every finite validator type. Exactly the type of
`Consensus.Shape.ShapeObligations.correct`. -/
def ObligationsSufficient : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    {F : ChainShapeFamily O Info} {K : Contract ProgressReq}, ShapeObligations F K →
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      CorrectProtocol (sysOf O (compiled F) V) (shapeProgress F V) K

/-- L2 beyond `CorrectProtocol`: with a validator count satisfying `Params.Room`,
a family whose progress fits its skeleton and
an admissible, progress-tolerant contract have active witnesses, including the bad-proposer witness
that gives `ProgressTolerant` its meaning (`RealizableActive.badProposer`). `ShapeObligations F K`
carries the three premises as fields. Exactly the type of `Consensus.Shape.regimes_realizable`. -/
def RegimesRealizable : Prop :=
  ∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
    (F : ChainShapeFamily O Info) (K : Contract ProgressReq),
    K.params.Admissible → ProgressFits K F → ProgressTolerant O K →
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      K.params.Room (Fintype.card V) → RealizableActive F K V

/-- L1: the system's log is the engine's communication. Exactly the type of
`Consensus.Model.sysOf_log_faithful`. -/
def LogFaithful : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    (r : (sysOf O F V).Run),
    (∀ v o t, ((sysOf O F V).log r).sent v ⟨r.1, o⟩ t ↔ r.2.releases v o t) ∧
    (∀ v o t, ((sysOf O F V).log r).recv v ⟨r.1, o⟩ t ↔ r.2.receives v o t) ∧
    (∀ v m t, ((sysOf O F V).log r).sent v m t ∨ ((sysOf O F V).log r).recv v m t →
      ∃ o, m = ⟨r.1, o⟩) ∧
    ((sysOf O F V).log r).inbox = r.2.inbox

/-- L1: on valid runs, for a node honest at the deadline and deadlines in the horizon, L0 `Held`
is engine `Run.Served`. Exactly the type of `Consensus.Model.Run.held_iff_served`. -/
def HeldIffServed : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O} {E : Env V}
    (rho : Run F E), rho.ExecutionValid → ∀ (o : (protoOf F E).Object) {w : V} {d : Time},
    w ∉ rho.faultyAt d → d ≤ rho.horizon →
      (CommLog.Held rho.point rho.log w o d ↔ rho.Served w o d)

end Consensus.Review

end
