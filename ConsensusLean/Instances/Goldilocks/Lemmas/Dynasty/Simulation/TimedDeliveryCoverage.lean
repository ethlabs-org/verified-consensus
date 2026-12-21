module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedAdmissionTags
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickLabels

public section

/-! # Admission coverage of native receipts

A receipt traversal with no labelled admission has no cuts. This uses the
native handler, including refusals and recursively processed children.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Goldilocks.AsChainShape
variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

open Shape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

end Consensus.Goldilocks.Dynasty.Simulation
end
