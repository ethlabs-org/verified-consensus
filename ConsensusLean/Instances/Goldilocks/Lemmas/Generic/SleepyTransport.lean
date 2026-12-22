module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.SleepyLayer1
import ConsensusLean.Lemmas.Problem.Facts.Regimes

public section

/-! # The committee window at earlier retention charges

Earlier retention charges keep more ready validators and fewer faulty validators. -/

namespace Consensus.Goldilocks.Generic.SleepyLayer1

open Shape Blocks

variable {P : Params} {A : NodeAC P}
  {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {rho : Model.Run (compiled F) E} {payload : A.Blk → Set Nat}

theorem committee_transport (M : RunMap rho payload)
    {fgHold : Time} (C : ACCorrectLocal A M.signer fgHold) : CommitteeTransport M C := by
  intro p b c W _ hc hW h0 h1 h t d ht htd hdb hne
  have hcount := h t ht (htd.trans (hdb.trans (min_le_left _ _))) hne
  simp only [le_refl, ↓reduceIte] at hcount
  exact p.ready_inter_lt_of_retain _ (by rw [← hW]; exact hdb.trans (min_le_right _ _)) hc h1 h0
    hcount

end Consensus.Goldilocks.Generic.SleepyLayer1

end
