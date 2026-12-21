module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Viability
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SourceLabels
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CommitteeBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Frontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Service

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

section Native

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (epochOf : Nat → Nat)
  (run : (dynastySys S epochOf V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
  (hcol : ¬ run.2.HashCollision)
  (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run)
  (hb : Valset.HorizonBudget _ (AsChainShape.interface S epochOf) run)

include hv hcol hobs hb

end Native

end Consensus.Goldilocks.Dynasty
end
