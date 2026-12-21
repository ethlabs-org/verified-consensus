module
public import ConsensusLean.Dynamic.Spec.Shape
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape

/-! # Engine readers over a compiled shape keep the shape's field types

`EngineReadouts` reads a weighted protocol family. For the compiled family of a weighted shape,
each field type, the run type of `consumed`, `acceptance` and `Pinned`, and the interface type
are definitionally the types they had when `EngineReadouts` read the shape itself, so the
dynasty adapter and every statement about it are unchanged. Each theorem below is `rfl` on the
old type, written out as it was. -/

@[expose] public section
namespace Consensus.Valset.EngineReadoutsTypes

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  (F : Shape.WChainShapeFamily O Info) (V : Type) [Fintype V]

theorem events_type :
    ((E : Env V) → (Fin (Fintype.card V) ≃ V) →
      Model.Event V ((Shape.compiledW F) (Model.pubOf E)).Object →
      ((Shape.compiledW F) (Model.pubOf E)).State →
      ((Shape.compiledW F) (Model.pubOf E)).State → Set (TestEvent V)) =
    ((E : Env V) → (Fin (Fintype.card V) ≃ V) →
      Model.Event V (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).Object →
      (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State →
      (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State → Set (TestEvent V)) :=
  rfl

theorem accepted_type :
    ((E : Env V) → (Fin (Fintype.card V) ≃ V) →
      Model.Event V ((Shape.compiledW F) (Model.pubOf E)).Object →
      ((Shape.compiledW F) (Model.pubOf E)).State →
      ((Shape.compiledW F) (Model.pubOf E)).State → TestEvent V → Option Ledger) =
    ((E : Env V) → (Fin (Fintype.card V) ≃ V) →
      Model.Event V (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).Object →
      (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State →
      (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State → TestEvent V →
        Option Ledger) :=
  rfl

theorem adopted_type :
    ((E : Env V) → V → ((Shape.compiledW F) (Model.pubOf E)).State → Ledger) =
    ((E : Env V) → V → (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State →
      Ledger) :=
  rfl

theorem governing_type :
    ((E : Env V) → (Fin (Fintype.card V) ≃ V) → V →
      ((Shape.compiledW F) (Model.pubOf E)).State → Set (Source V)) =
    ((E : Env V) → (Fin (Fintype.card V) ≃ V) → V →
      (Model.protoOf (Shape.compiled (Shape.unweighted F)) E).State → Set (Source V)) :=
  rfl

/-- `consumed`, `acceptance` and `Pinned` range over the runs of the same weighted system. -/
theorem run_type [DecidableEq V] :
    (Model.wsysOf O (Shape.compiledW F) V).Run = (Shape.WSys F V).Run := rfl

theorem interface_type [DecidableEq V] :
    Interface (Model.wsysOf O (Shape.compiledW F) V) = Interface (Shape.WSys F V) := rfl

/-- The dynasty adapter's engine readers: their state type is the dynasty shape's state. -/
theorem dynasty_adopted_type (S : Goldilocks.AsChainShape.Setup) (epochOf : Nat → Nat) :
    ((E : Env V) → V →
        ((Shape.compiledW (Goldilocks.Dynasty.AsChainShape.goldilocks S epochOf))
          (Model.pubOf E)).State → Ledger) =
      ((E : Env V) → V → (Model.protoOf (Shape.compiled
        (Shape.unweighted (Goldilocks.Dynasty.AsChainShape.goldilocks S epochOf))) E).State →
          Ledger) :=
  adopted_type _ V

end Consensus.Valset.EngineReadoutsTypes
end
