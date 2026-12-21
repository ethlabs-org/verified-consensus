module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.FrontierCompare

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (epochOf : Nat → Nat)
  (run : (dynastySys S epochOf V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
  (hcol : ¬ run.2.HashCollision)
  (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run)

include hv hcol hobs

end Consensus.Goldilocks.Dynasty
end
