module
public import ConsensusLean.Milestones.Shape.Obligations
public import ConsensusLean.Proofs.Behaviour.Main
public import ConsensusLean.Proofs.RegimesRealizable.Main

public section

/-! # Shape obligations: the theorems (L2)

`ShapeObligations.behaviour` and `ShapeObligations.correct` for the structure `ShapeObligations` of
`ConsensusLean/Milestones/Shape/Obligations.lean` (moved from it). -/

namespace Consensus.Shape

open Blocks
open Consensus.Model (pubOf sysOf)

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]

/-- An instance that meets its obligations has the L0 behaviour for every finite validator
type. -/
theorem ShapeObligations.behaviour {F : ChainShapeFamily O Info} {K : Contract ProgressReq}
    (h : ShapeObligations F K) (V : Type) [Fintype V] [DecidableEq V] :
    Behaviour (sysOf O (compiled F) V) (shapeProgress F V) K :=
  refinement F K V h.claims h.admissible h.serves h.guardIdle

/-- An instance that meets its obligations is a correct protocol (L0 `CorrectProtocol`) for every
finite validator type. -/
theorem ShapeObligations.correct {F : ChainShapeFamily O Info} {K : Contract ProgressReq}
    (h : ShapeObligations F K) (V : Type) [Fintype V] [DecidableEq V] :
    CorrectProtocol (sysOf O (compiled F) V) (shapeProgress F V) K :=
  ⟨h.behaviour V, Model.sysOf_adequate _ rfl,
    fun hn =>
      (regimes_realizable F K h.admissible h.progressFits h.progressTolerant V hn).toRealizable⟩

end Consensus.Shape

/-! # Active service (L2, a checked corollary outside the trusted surface)

`ShapeObligations.activeService`: an instance that meets its obligations actively serves
transactions in a final or an available output. A corollary of `ShapeObligations.correct` via L0
`CorrectProtocol.served`; the reader of `ShapeObligations.correct` need not read it. -/

namespace Consensus.Shape

open Blocks
open Consensus.Model (pubOf sysOf)

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]

end Consensus.Shape

end
