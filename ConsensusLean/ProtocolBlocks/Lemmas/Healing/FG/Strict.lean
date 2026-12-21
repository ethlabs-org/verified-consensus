module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality

/-! # FG store: the finalized block is strictly below its finalizer

In a reachable store, `Σ.F` other than genesis is finalized by the state of a strict descendant in
the tree (`F_lt_finalizer`). `Σ.F = Σ.J` itself is possible away from genesis: a chain state can
finalize its latest justified pair, and `update_finality` then moves `Σ.F` onto `Σ.J`. -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Consensus.Goldilocks.Store

/-- **The finalizer of `Σ.F` strictly extends it**, for any quorum rule: the finalized block has the
height that its finalizer finalizes, which is below the finalizer's own height. -/
theorem F_lt_finalizer {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP}
    (hr : st.Reachable acp₀) (hF : st.F ≠ P.genesisBlock acp₀) :
    ∃ B ∈ st.tree, (st.σ B.root).F = st.F.root ∧ st.Anc st.F B ∧ st.F ≠ B := by
  obtain ⟨hFt, -, -, -, -, -, W, hW, hWF⟩ := cache_invariants P ACP acp₀ st hr
  obtain ⟨-, ⟨hinj, -⟩, hg, -⟩ := accepted_tree P ACP acp₀ st hr
  obtain ⟨X, hX, hXr, hXW⟩ := (entry_state_of_source P ACP acp₀ st hr W hW).2.1
  obtain rfl := hinj hX hFt (hXr.trans hWF)
  refine ⟨W, hW, hWF, hXW, ?_⟩
  rintro rfl
  rcases fin_pair_self_entry hr hW with ⟨h0, -⟩ | ⟨E, hE, hEr, hEh, -⟩
  · exact hF (hinj hW hg (hWF.symm.trans h0))
  · obtain rfl := hinj hE hW (hEr.trans hWF)
    obtain ⟨-, h1, h2, -⟩ :=
      FG.chain_invariants P.fg _ _ (chain_state_of_chain P ACP acp₀ st hr _ hW).choose_spec.2.2.2
    omega

end

end Consensus.ProtocolBlocks

end
