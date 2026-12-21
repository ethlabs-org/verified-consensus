module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftHonestRow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Viability

public section

/-! # Native full-read viability

Ancestor replay discharges the crossing-row input of the shared kernel.
Only configurations actually used on the replay path consume the budget.
-/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

section Sources

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (epochOf : Nat → Nat)
  (run : (dynastySys S epochOf V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
  (hb : Valset.HorizonBudget _ (AsChainShape.interface S epochOf) run)
  (law) (labels) (proposer) (dg) (ini)
  (facts : Compose.Growing.SleepyKernel.Facts law labels run.2.horizon proposer dg
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
    (projectedTrace S epochOf run.2 hn) ini)

include hv hb facts

end Sources

end Consensus.Goldilocks.Dynasty
end
