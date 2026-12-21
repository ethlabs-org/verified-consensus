module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Joined
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Growing

public section

/-! # Native inputs to the finite sleepy rows

These bridges use the actual dynasty execution. In particular, frame validity
and the population counts do not assume execution of the stock FG handler.
The service bridge keeps native AC synchrony and node acceptance relay separate.
-/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

end Consensus.Goldilocks.Dynasty
end
