module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/Retention/Records.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

/-- Two self-entries at the same height below one held carrier are the same block. -/
theorem self_entries_eq {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {X J Y : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hJ : J ∈ st.tree) (hXY : st.Anc X Y) (hJY : st.Anc J Y)
    (hh : (st.σ X.root).h = (st.σ J.root).h)
    (hXT : (st.σ X.root).Th = X.root) (hJT : (st.σ J.root).Th = J.root) : X = J := by
  have hcoh := (Goldilocks.Store.accepted_tree P ACP acp₀ st hr).2.1
  apply hcoh.1 hX hJ
  rcases Anc.total hcoh hXY hJY with h | h
  · exact hXT.symm.trans ((Goldilocks.Healing.Th_eq_of_anc hr h hh.symm).symm.trans hJT)
  · exact hXT.symm.trans ((Goldilocks.Healing.Th_eq_of_anc hr h hh).trans hJT)

/-- **The justification and the pending pairs of a held block name entries of its chain**
(G0.2 (h)): the justification at `h_j ≥ 1`, and each pending pair `(j, T)`, is the root of an
ancestor whose state has height `j` and itself as entry. -/
theorem chain_pairs_entry {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    (1 ≤ (st.σ W.root).hj → ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = (st.σ W.root).J ∧
      (st.σ Z.root).h = (st.σ W.root).hj ∧ (st.σ Z.root).Th = Z.root) ∧
    ∀ p ∈ (st.σ W.root).pending, ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = p.2 ∧
      (st.σ Z.root).h = p.1 ∧ (st.σ Z.root).Th = Z.root :=
  have hC := (held_certified hr hW).2
  ⟨fun h1 => let ⟨_, _, _, hd, hS, _⟩ := hC.justified h1; held_justified hr hW hd hS,
    fun p hp => let ⟨_, _, _, hd, hS, _⟩ := hC.pending p hp; held_justified hr hW hd hS⟩

end Consensus.ProtocolBlocks

end
