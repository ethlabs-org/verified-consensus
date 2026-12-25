module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Records

public section

/-! # Goldilocks Obligations: the finality pair of an entry state (the fin-pair link)

A window that justifies an entry asks that each honest target attestation for
`(h, T)` carries, as its finality pair, `(σ.h_j, σ.J)` of every held honest state `σ` with
`σ.T_h = T` that has its previous height justified with that pair pending. The attestation that
an awake validator signs for the target carries `Λ.finality_pair(σe)` of the entry state `σe =
σ[T]`. These agree exactly when the record permits `(σ.h_j, σ.J)`:

* `J_hj_eq_of_anc` (Healing/FG/Quorum): along ancestry at one height, `J` and `h_j` stay.
  `pending` is not constant within a height (the prune of `finalize` drops pairs), but
  `finality_pair` at an entry whose previous height is justified does not read it.
* `entry_J_hj`: the entry block of a held block has the same `h`, `T_h`, `J`, `h_j`. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

/-- **The entry block of a held block** has its height, entry, `J` and `h_j`. -/
theorem entry_J_hj {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∃ E ∈ st.tree, E.root = (st.σ W.root).Th ∧ st.Anc E W ∧
      (st.σ E.root).h = (st.σ W.root).h ∧ (st.σ E.root).Th = (st.σ W.root).Th ∧
      (st.σ E.root).J = (st.σ W.root).J ∧ (st.σ E.root).hj = (st.σ W.root).hj := by
  obtain ⟨⟨E, hE, hEr, hEW, hEh, hET⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr _ hW
  obtain ⟨hJ, hj⟩ := J_hj_eq_of_anc hr hEW hEh.symm
  exact ⟨E, hE, hEr, hEW, hEh, hET, hJ.symm, hj.symm⟩

end Consensus.ProtocolBlocks

end
