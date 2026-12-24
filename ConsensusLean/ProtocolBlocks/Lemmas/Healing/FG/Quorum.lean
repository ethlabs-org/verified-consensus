module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Records
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits

/-! The store-level `h_j` bounds of held blocks (`hj_lt_h`, `J_entry_of_reachable`, `J_height_le`),
and how the justification moves along ancestry (`J_hj_of_anc`, `J_hj_eq_of_anc`). -/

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

/-- **The justification along ancestry**: a held descendant has the same justification, or one at
least as high as the ancestor's height. -/
theorem J_hj_of_anc (hr : st.Reachable acp₀) {A W : NodeBlock P ACP} (h : st.Anc A W) :
    ((st.σ W.root).J = (st.σ A.root).J ∧ (st.σ W.root).hj = (st.σ A.root).hj) ∨
      (st.σ A.root).h ≤ (st.σ W.root).hj := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | tail hAW' hp ih =>
    obtain ⟨-, -, -, hst⟩ := hr.step_σ hp.2.1 hp.2.2
    have hle := Goldilocks.Healing.h_le_of_store_anc hr hAW'
    have hjh := hj_lt_h hr hp.1
    rcases (Store.step_fields hst).2 with ⟨e2, e1⟩ | ⟨-, e1⟩
    · exact ih.imp (fun f => ⟨e2.trans f.1, e1.trans f.2⟩) fun f => by omega
    · exact Or.inr (by omega)

/-- **Along ancestry at one height, `J` and `h_j` stay.** -/
theorem J_hj_eq_of_anc (hr : st.Reachable acp₀) {A W : NodeBlock P ACP} (h : st.Anc A W)
    (hh : (st.σ W.root).h = (st.σ A.root).h) :
    (st.σ W.root).J = (st.σ A.root).J ∧ (st.σ W.root).hj = (st.σ A.root).hj := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, -, hp⟩
  · exact ⟨rfl, rfl⟩
  · have := hj_lt_h hr hp.2.1
    exact (J_hj_of_anc hr h).resolve_right (by omega)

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

end

end

end Consensus.ProtocolBlocks

end
