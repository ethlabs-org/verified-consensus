module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Records
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits

/-! The prefix-local quorum-free core at one reachable FG store (`entry_kept`) and the store-level
`h_j` bounds of held blocks (`hj_lt_h`, `J_entry_of_reachable`, `J_height_le`). The Goldilocks
proofs use these declarations directly. -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- The state of a held block is above its justification: `h_j < h`. -/
theorem hj_lt_h (hr : st.Reachable acp₀) {B : NodeBlock P ACP} (hB : B ∈ st.tree) :
    (st.σ B.root).hj < (st.σ B.root).h := by
  obtain ⟨c, -, -, -, hc⟩ := Goldilocks.Store.chain_state_of_chain P ACP acp₀ _ hr B hB
  exact (FG.chain_invariants P.fg _ _ hc).2.2.1

/-- The justification of a held block's state names a held ancestor: genesis, or the entry of
the justified height. -/
theorem J_entry_of_reachable (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∃ E ∈ st.tree, E.root = (st.σ W.root).J ∧ st.Anc E W ∧ (E = P.genesisBlock acp₀ ∨
      ((st.σ E.root).h = (st.σ W.root).hj ∧ (st.σ E.root).Th = E.root)) := by
  obtain ⟨E, hE, hEr, hEW, hcase⟩ := Goldilocks.Store.J_entry_hj P ACP hr hW
  exact ⟨E, hE, hEr, hEW, hcase.imp And.left id⟩

/-- The block named by a justification has at least its recorded height, including genesis. -/
theorem J_height_le (hr : st.Reachable acp₀) {W J : NodeBlock P ACP}
    (hW : W ∈ st.tree) (hJ : J ∈ st.tree) (hJr : J.root = (st.σ W.root).J) :
    (st.σ W.root).hj ≤ (st.σ J.root).h := by
  obtain ⟨E, hE, hEr, -, hcase⟩ := Goldilocks.Store.J_entry_hj P ACP hr hW
  obtain rfl : E = J := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.1.1
    hE hJ (hEr.trans hJr.symm)
  rcases hcase with ⟨-, hh⟩ | ⟨hh, -⟩
  · rw [hh]; exact Nat.zero_le _
  · exact hh.ge

/-- **The prefix-local quorum-free core** (G1.10 at one store). When every certificate has an
attestation in `G` and none of those on a block of the store names `E`, every held block above an
ancestor with entry `E` keeps that ancestor's height and the entry `E`. -/
theorem entry_kept (hr : st.Reachable acp₀) {G : FG.Att P.n → Prop} (hG : st.CertRows G)
    {E : NodeBlock P ACP} (hE : ∀ W ∈ st.tree, ∀ a ∈ W.fgPayload, a.T = E.root → ¬ G a)
    {A X : NodeBlock P ACP} (hAX : st.Anc A X) (hATh : (st.σ A.root).Th = E.root) :
    (st.σ X.root).h = (st.σ A.root).h ∧ (st.σ X.root).Th = E.root := by
  have he : (st.σ X.root).h = (st.σ A.root).h := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (Goldilocks.Healing.h_le_of_store_anc hr hAX)
    have hne : A ≠ X := by rintro rfl; exact lt_irrefl _ hlt
    obtain ⟨hA, hX⟩ := Anc.mem hAX hne
    obtain ⟨W, hW, -, a, ha, ⟨-, haT⟩, hGa⟩ := hG.left_row hr hA hX hAX hlt
    exact hE W hW a ha (haT.trans hATh) hGa
  exact ⟨he, (Goldilocks.Healing.Th_eq_of_anc hr hAX he).trans hATh⟩

end

end

end Consensus.ProtocolBlocks

end
