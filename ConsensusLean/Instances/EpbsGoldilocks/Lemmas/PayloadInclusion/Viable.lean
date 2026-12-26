module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SharedViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

public section

/-! # A block stays viable while only its children are newer

`parent_mem_viableHeads_of_line` shows that the parent of one given block is viable. A faulty
proposer of the next slot may sign several blocks, or none, and honest finality votes may already
name one of them before the last honest voter of that slot acts. The version here does not single
out a child: every honest finality vote names a block at or below `R`, or a block above `R` on which
nothing is built yet. -/

namespace Consensus.EpbsGoldilocks

open Consensus.Goldilocks

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- **A block above the finalized tip is a viable head**, if every certificate has a row satisfying
`G` and each such row above height `H` names a block at or below `R`, or a block above `R` without a
held descendant. The top height's entry then is at or below `R`, since nothing is built on the
others, so `h_max ≤ h(R) + 1`; and a justification at the height of `R` is not above `R`, since the
block justified at a height is the first one of that height. -/
theorem mem_viableHeads_of_leaves {st : Store P ACP} (hr : st.Reachable acp₀)
    {G : FG.Att P.n → Prop} (hG : st.CertRows G) (H : Nat) {R : NodeBlock P ACP}
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, G a → H < a.h → ∀ E ∈ st.tree, E.root = a.T →
      st.Anc E R ∨ (st.Anc R E ∧ ∀ Y ∈ st.tree, st.Anc E Y → Y = E))
    (hR : R ∈ st.tree) (hF : st.Anc st.F R) (hh : H + 1 ≤ (st.σ R.root).h) :
    R ∈ st.toFrame.viableHeads := by
  have hcoh := (Store.accepted_tree P ACP acp₀ _ hr).2.1
  obtain ⟨-, hJt, -, -, -, ⟨X, hX, hXh⟩, -⟩ := Store.cache_invariants _ _ _ _ hr
  have hmax : st.hmax ≤ (st.σ R.root).h + 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨Z, -, hZX, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
      ProtocolBlocks.entry_att_of_lt hr hG hX (st.hmax - 1) (by omega) (by omega)
    obtain ⟨E, hE, hEX, hEh, hET⟩ :=
      Store.entry_at_height P ACP hr hX (h := st.hmax - 1) (by omega) (by omega)
    have hZT : (st.σ Z.root).Th = E.root := by
      rcases Goldilocks.Anc.total hcoh hZX hEX with h | h
      · exact (Goldilocks.Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm).symm).symm.trans hET
      · exact (Goldilocks.Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm)).trans hET
    rcases hT Y hY a ha haH (by omega) E hE (hZT ▸ haT).symm with hER | ⟨-, hleaf⟩
    · have := Goldilocks.Healing.h_le_of_store_anc hr hER
      omega
    · have := hleaf X hX hEX
      subst this
      omega
  refine ⟨hR, hF, ?_⟩
  rw [Store.isViable_iff]
  by_cases hm : st.hmax ≤ (st.σ R.root).h
  · exact Or.inl hm
  have hjm := ProtocolBlocks.hj_lt_hmax_of_reachable hr
  refine Or.inr ⟨by omega, ?_⟩
  by_cases hj : st.hj + 1 < st.hmax
  · exact Or.inl hj
  right
  obtain ⟨Y, hY, a, ha, haH, haHa, haT⟩ := ProtocolBlocks.J_honest_att hr hG (H := H) (by omega)
  rcases hT Y hY a ha haH haHa st.J hJt haT.symm with h | ⟨hRJ, -⟩
  · exact h
  rcases ProtocolBlocks.J_self_entry hr with ⟨-, h0⟩ | ⟨hJh, hJT⟩
  · omega
  obtain ⟨E, hE, hER, hEh, hET⟩ :=
    Store.entry_at_height P ACP hr hR (h := (st.σ R.root).h) (by omega) le_rfl
  have h1 := Goldilocks.Healing.Th_eq_of_anc hr hRJ (by omega)
  have h2 := Goldilocks.Healing.Th_eq_of_anc hr hER hEh.symm
  obtain rfl : E = st.J := hcoh.1 hE hJt (by rw [← hET, ← h2, ← h1, hJT])
  exact hER

end Consensus.EpbsGoldilocks

end
