module
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # A store with too few signers takes every new child of genesis

* `finalized_eq_genesis`: with fewer than `q` signers of the attestations in held blocks, nothing
  but genesis is finalized.
* `onBlock_genesis_child`: the store then takes a new block on genesis without attestations.
* `genesis_child_conflicts`: such a block conflicts with every held block of an earlier slot. -/

namespace Consensus.ProtocolBlocks
open Goldilocks Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **Without a quorum of signers nothing is finalized.** -/
theorem finalized_eq_genesis [P.fg.StockRule] (hr : st.Reachable acp₀) {s : Finset (Fin P.n)}
    (hs : s.card < P.fg.q) (h : ∀ B ∈ st.tree, ∀ a ∈ B.fgPayload, a.val ∈ s) :
    st.F = P.genesisBlock acp₀ := by
  obtain ⟨hF, -, -, -, -, -, B, hB, hBF⟩ := cache_invariants _ _ _ _ hr
  obtain ⟨-, hU, hg, -⟩ := accepted_tree _ _ _ _ hr
  obtain ⟨hc, hcert⟩ := held_certified hr hB
  have h0 : (st.σ B.root).hF = 0 := by
    by_contra h0
    obtain ⟨d, D, S, hd, hS, hv⟩ := hcert.final (Nat.one_le_iff_ne_zero.2 h0)
    have hq : P.fg.quorum.On (d ++ [D]) S := let ⟨_, _, _, _, h, _⟩ := hS; h
    refine absurd (Finset.card_le_card fun v hvS => ?_) (hs.trans_le (P.fg.on_iff.1 hq)).not_ge
    obtain ⟨a, ha, rfl, -⟩ := hv v hvS
    obtain ⟨Y, hY, -, haY⟩ := held_chainAtts hr hB ((hd.sublist.flatMap _).subset ha)
    exact h Y hY a haY
  exact hU.1 hF hg (hBF.symm.trans ((FG.chain_invariants P.fg _ _ hc).2.2.2.2.1 h0))

/-- A block on genesis, not held yet and without attestations, is taken while nothing but genesis is
finalized. -/
theorem onBlock_genesis_child (hr : st.Reachable acp₀) (hF : st.F = P.genesisBlock acp₀)
    {B : NodeBlock P ACP} (hp : B.parent = some P.genesisRoot) (hnew : st.blocks B.root = none)
    (hs : 0 < B.slot) (ha : B.fgPayload = []) : ∃ st', st.onBlock B = some st' := by
  obtain ⟨-, -, hg, -⟩ := accepted_tree _ _ _ _ hr
  have hg' : st.blocks P.genesisRoot = some (P.genesisBlock acp₀) := hg
  have hanc : Goldilocks.Anc (insert B st.tree) st.F B := by
    rw [hF]
    exact .single ⟨Set.mem_insert_of_mem _ hg, Set.mem_insert _ _, hp⟩
  have hσ : ∃ σ', P.fg.stateTransition (st.σ P.genesisRoot) B.fgView = some σ' := by
    rw [hr.σ_genesis]
    unfold FG.FGParams.stateTransition
    have h : ∀ a ∈ B.fgView.atts, a.WellFormed ∧ (FG.ChainState.init P.fg).validAtt a := by
      rw [show B.fgView.atts = [] from ha]
      simp
    exact ⟨_, ite_eq_left ⟨hs, h⟩⟩
  obtain ⟨σ', hσ⟩ := hσ
  unfold Store.onBlock
  simp only [hp, hnew, hg', hσ, Option.isSome_none, Option.isNone_some, Bool.false_eq_true,
    false_or, not_true_eq_false, hanc, ite_false]
  exact ⟨_, rfl⟩

/-- A block on genesis conflicts with every held block of an earlier slot but genesis. -/
theorem genesis_child_conflicts (hr : st.Reachable acp₀) {B Y : NodeBlock P ACP}
    (hp : B.parent = some P.genesisRoot) (hY : Y ∈ st.tree)
    (hg : Y.root ≠ P.genesisRoot) (hs : Y.slot < B.slot) : ¬ Goldilocks.Compatible st.tree Y B := by
  obtain ⟨-, hU, hgen, -⟩ := accepted_tree _ _ _ _ hr
  rintro (h | h)
  · rcases h.cases_tail with rfl | ⟨A, hYA, -, -, hA⟩
    · exact lt_irrefl _ hs
    · rcases hYA.cases_tail with rfl | ⟨C, -, -, hAm, hC⟩
      · exact hg (Option.some.inj (hA.symm.trans hp))
      · obtain rfl := hU.1 hAm hgen (Option.some.inj (hA.symm.trans hp))
        cases hC
  · refine absurd hs (not_lt.2 ?_)
    clear hs hg hY
    induction h with
    | refl => exact le_rfl
    | tail _ hAC ih => exact ih.trans (hU.2 _ hAC.1 _ hAC.2.1 hAC.2.2).le

end Consensus.ProtocolBlocks
end
