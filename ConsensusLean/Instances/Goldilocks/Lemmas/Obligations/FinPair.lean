module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Quorum
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.FinPair

public section

/-! # Goldilocks Obligations: the finality pair of an entry state (the fin-pair link)

A window that justifies an entry asks that each honest target attestation for
`(h, T)` carries, as its finality pair, `(σ.h_j, σ.J)` of every held honest state `σ` with
`σ.T_h = T` that has its previous height justified with that pair pending. The attestation that
an awake validator signs for the target carries `Λ.finality_pair(σe)` of the entry state `σe =
σ[T]`. These agree exactly when the record permits `(σ.h_j, σ.J)`:

* `J_hj_eq_of_anc`: along ancestry at one height, `J` and `h_j` stay (only a justification, which
  advances the height, sets them). `pending` is not constant within a height (the prune of
  `finalize` drops pairs), but `finality_pair` at an entry whose previous height is justified does
  not read it.
* `entry_J_hj`: the entry block of a held block has the same `h`, `T_h`, `J`, `h_j`. -/

namespace Consensus.Goldilocks.Healing

/-- **Along ancestry at one height, `J` and `h_j` stay.** -/
theorem J_hj_eq_of_anc {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {A W : NodeBlock P ACP} (h : st.Anc A W)
    (hh : (st.σ W.root).h = (st.σ A.root).h) :
    (st.σ W.root).J = (st.σ A.root).J ∧ (st.σ W.root).hj = (st.σ A.root).hj := by
  exact Consensus.ProtocolBlocks.J_hj_eq_of_anc hr h hh

/-- **The entry block of a held block** has its height, entry, `J` and `h_j`. -/
theorem entry_J_hj {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∃ E ∈ st.tree, E.root = (st.σ W.root).Th ∧ st.Anc E W ∧
      (st.σ E.root).h = (st.σ W.root).h ∧ (st.σ E.root).Th = (st.σ W.root).Th ∧
      (st.σ E.root).J = (st.σ W.root).J ∧ (st.σ E.root).hj = (st.σ W.root).hj := by
  exact Consensus.ProtocolBlocks.entry_J_hj hr hW

end Consensus.Goldilocks.Healing

namespace Consensus.Goldilocks.Obligations

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

end Consensus.Goldilocks.Obligations

end
