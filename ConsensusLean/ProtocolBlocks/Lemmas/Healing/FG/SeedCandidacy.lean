module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `FGStore/SeedCandidacy.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Consensus.Goldilocks.Store

variable {p : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store p ACP}

/-- Ancestry in a coherent universe containing the tree of a reachable store, down to a held
block, is ancestry in the tree (the tree extends genesis). -/
theorem anc_of_anc_universe (hreach : st.Reachable acp₀) {U : Set (NodeBlock p ACP)}
    (hU : Coherent U) (hsub : st.tree ⊆ U) {A C : NodeBlock p ACP} (h : Goldilocks.Anc U A C)
    (hC : C ∈ st.tree) : st.Anc A C := by
  induction h with
  | refl => exact .refl
  | tail _ hYC ih =>
    rcases ((accepted_tree _ _ _ _ hreach).2.2.2 _ hC).cases_tail with hg | ⟨Z, -, hZ⟩
    · exact absurd hYC.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
    obtain rfl : Z = _ := hU.1 (hsub hZ.1) hYC.1 (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
    exact (ih hZ.1).tail hZ

end

end Consensus.ProtocolBlocks

end
