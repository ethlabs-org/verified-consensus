module
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
public import ConsensusLean.Dynamic.Spec.Shape
public import ConsensusLean.Spec.Shape.Compile
public import ConsensusLean.Spec.Model.Run

/-! # Short names for the compiled dynasty protocol

Notation-like abbreviations for the compiled canonical dynasty family, its protocol in an
environment and its weighted system. They are reducible, so `exact` and `simp` see through
them to the spelled-out expressions. -/

public section
namespace Consensus.Goldilocks.Dynasty

/-- The compiled protocol family of the canonical dynasty shape. -/
noncomputable abbrev dynastyFamily (S : Goldilocks.AsChainShape.Setup) (epochOf : Nat → Nat) :
    Model.ProtocolFamily Goldilocks.AsChainShape.schema :=
  Shape.compiled (Shape.unweighted (Dynasty.AsChainShape.goldilocks S epochOf))

/-- The compiled dynasty protocol in environment `E`, `protoOf (dynastyFamily S epochOf) E`.
The body spells the family out, so unfolding `dynastyProto` alone yields the expression that
existing `simp only [dynastyProto]` calls expect. -/
noncomputable abbrev dynastyProto {V : Type} [Fintype V]
    (S : Goldilocks.AsChainShape.Setup) (epochOf : Nat → Nat) (E : Env V) :=
  Model.protoOf (Shape.compiled (Shape.unweighted (Dynasty.AsChainShape.goldilocks S epochOf))) E

/-- The weighted system of the canonical dynasty shape over validators `V`. -/
noncomputable abbrev dynastySys (S : Goldilocks.AsChainShape.Setup) (epochOf : Nat → Nat)
    (V : Type) [Fintype V] [DecidableEq V] : WSystem V :=
  Shape.WSys (Dynasty.AsChainShape.goldilocks S epochOf) V

end Consensus.Goldilocks.Dynasty
end
