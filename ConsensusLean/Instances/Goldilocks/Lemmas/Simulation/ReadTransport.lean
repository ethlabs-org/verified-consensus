module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Chains
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape

public section

/-! # The step of R.7 compatible reads

`chainTo_compatible`: two reachable stores inside one coherent block set have prefix-related header
chains at two of their blocks that are compatible in that set (`chainTo_prefix_of_anc`). The caller
supplies the stores and the coherent block set (`Growing/Simulation/Endpoint/Rules`). -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape
open Consensus.Model (pubOf)

/-- **Compatible held blocks have prefix-related header chains.** For two reachable stores whose
trees lie in a coherent set `U`, blocks `B` and `C` held by the first and second store that are
compatible in `U` have header chains of which one is a prefix of the other. -/
theorem chainTo_compatible {sp : AC.ACParams} {acp₀ : AC.Payload sp.n}
    {st st' : Store sp.toParams (AC.Payload sp.n)} (hr : st.Reachable acp₀)
    (hr' : st'.Reachable acp₀) {U : Set (Blk sp)} (hU : Coherent U) (hs : st.tree ⊆ U)
    (hs' : st'.tree ⊆ U) {B C : Blk sp} (hB : B ∈ st.tree) (hC : C ∈ st'.tree)
    (hc : Compatible U B C) :
    Consensus.Compatible (chainTo st.blocks (B.slot + 1) B)
      (chainTo st'.blocks (C.slot + 1) C) := by
  rcases hc with hc | hc
  · exact .inl (chainTo_prefix_of_anc hr hr' hU hs hs' hB hC hc)
  · exact .inr (chainTo_prefix_of_anc hr' hr hU hs' hs hC hB hc)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

end Consensus.Goldilocks.Simulation

end
