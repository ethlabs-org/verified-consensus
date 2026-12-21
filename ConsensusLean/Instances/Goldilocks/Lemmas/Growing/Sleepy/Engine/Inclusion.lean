module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Reads
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Inclusion

public section

/-! # Finite sleepy inclusion of the engine under growing faults

`sleepy_include_finite_at`: a proposal released at `τ` by a proposer ready at `τ` and honest
through its hold `Δ` is in the read of every node ready at `t ∈ [τ + 6Δ, b]`. It is the static
finite consumer without a constant-fault premise: the proposer and the readers are honest at
their own times. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation
open Shape
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

end Consensus.Goldilocks.Obligations.Growing

end
