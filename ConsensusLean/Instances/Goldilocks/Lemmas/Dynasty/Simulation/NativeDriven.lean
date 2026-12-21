module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockValidity
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

end Consensus.Goldilocks.Dynasty.Simulation

end
