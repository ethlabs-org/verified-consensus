module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Results
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

public section

/-! # Goldilocks FG store: finalized safety (G1.4)

Two honest finalized tips that conflict are the finalizations of two accepted chains that
finalize conflicting blocks (G0.3, G0.1), so accountable safety (G1.3) gives `2q − n` validators
with a slashable pair on the two chains; one of them is honest. Its two attestations were
processed by the honest nodes that accepted the blocks carrying them, so (unforgeability) it
signed both, and they are outputs of one client run (`signed_run`): client safety (G0.5)
excludes the pair. -/

namespace Consensus.Goldilocks.Store

section Frame

variable {P : Params} {ACP : Type}

theorem isViable_iff (st : Store P ACP) (B : NodeBlock P ACP) :
    st.IsViable B ↔ st.hmax ≤ (st.σ B.root).h ∨
      ((st.σ B.root).h + 1 = st.hmax ∧ (st.hj + 1 < st.hmax ∨ st.Anc st.J B)) := by
  rfl

theorem toFrame_tree (st : Store P ACP) :
    st.toFrame.tree = {B | B ∈ st.tree ∧ st.Anc st.F B} := by
  rfl

theorem toFrame_F (st : Store P ACP) : st.toFrame.F = st.F := by rfl

theorem toFrame_viableHeads (st : Store P ACP) :
    st.toFrame.viableHeads = {B | B ∈ st.tree ∧ st.Anc st.F B ∧ st.IsViable B} := by
  rfl

end Frame

/-- Every block of a chain of `S` linked from `A ∈ S` (and `A`) is an ancestor of its last
block. -/
theorem anc_of_linked {P : Params} {ACP : Type} {S : Set (NodeBlock P ACP)} :
    ∀ (c : List (NodeBlock P ACP)) (A : NodeBlock P ACP), A ∈ S → (∀ X ∈ c, X ∈ S) →
      c.map Block.parent = ((A.root :: c.map Block.root).take c.length).map some →
      ∀ B, (A :: c).getLast? = some B → ∀ X ∈ A :: c, Goldilocks.Anc S X B
  | [], A, _, _, _, B, hB, X, hX => by
    simp only [List.getLast?_singleton, Option.some.injEq, List.mem_singleton] at hB hX
    exact hX ▸ hB ▸ .refl
  | C :: c, A, hA, hc, hl, B, hB, X, hX => by
    simp only [List.map_cons, List.length_cons, List.take_succ_cons, List.cons.injEq] at hl
    rw [List.getLast?_cons_cons] at hB
    have ih := anc_of_linked c C (hc C List.mem_cons_self)
      (fun X hX => hc X (List.mem_cons_of_mem _ hX)) hl.2 B hB
    rcases List.mem_cons.1 hX with rfl | hX
    · exact .head ⟨hA, hc C List.mem_cons_self, hl.1⟩ (ih C List.mem_cons_self)
    · exact ih X hX

/-- **What one reachable store gives**, for any coherent set `U` that contains its tree: a chain
whose state finalizes its finalized tip, every block of `U` named by a root of the chain is
compatible with that tip, and the chain is that of a block `B` of the tree (each attestation of the
chain is in the payload of an ancestor of `B` there). Nothing is assumed about who signed the
attestations. -/
theorem finalized_chain_of_reachable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hR : st.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U) (hsub : st.tree ⊆ U) :
    ∃ c σ, P.fg.chainState c = some σ ∧ σ.F = st.F.root ∧
      st.F ∈ U ∧ (∀ X ∈ U, X.root ∈ P.fg.roots c → Compatible U X st.F) ∧
      ∃ B ∈ st.tree, ∀ a ∈ P.fg.chainAtts c,
        ∃ Y ∈ st.tree, st.Anc Y B ∧ a ∈ Y.fgPayload := by
  obtain ⟨hF, -, -, -, -, -, B, hB, hBF⟩ := cache_invariants P ACP acp₀ _ hR
  obtain ⟨c, hc, hl, hlast, hσ⟩ := chain_state_of_chain P ACP acp₀ _ hR B hB
  obtain ⟨-, hcoh, hg, -⟩ := accepted_tree P ACP acp₀ _ hR
  obtain ⟨-, ⟨X', hX', hX'r, hX'B⟩, -⟩ := entry_state_of_source P ACP acp₀ _ hR B hB
  rw [hU.1 (hsub hX') (hsub hF) (hX'r.trans hBF)] at hX'B
  have hanc := anc_of_linked c _ hg hc hl B (by
    rcases hlast with ⟨rfl, rfl⟩ | h
    · rfl
    · simp [List.getLast?_cons, h])
  refine ⟨_, _, hσ, hBF, hsub hF, fun X hXU hX => ?_, B, hB, fun a ha => ?_⟩
  · obtain ⟨Y, hY, hYX⟩ : ∃ Y ∈ P.genesisBlock acp₀ :: c, Y.root = X.root := by
      simpa [FG.FGParams.roots, Block.fgView, Params.fg, Params.genesisBlock, eq_comm] using hX
    have hYt : Y ∈ st.tree := by
      rcases List.mem_cons.1 hY with rfl | h
      exacts [hg, hc _ h]
    rw [← hU.1 (hsub hYt) hXU hYX]
    exact (Goldilocks.Anc.total hcoh (hanc Y hY) hX'B).imp (Anc.mono hsub) (Anc.mono hsub)
  · obtain ⟨_, hX, haX⟩ := List.mem_flatMap.1 ha
    obtain ⟨X, hXc, rfl⟩ := List.mem_map.1 hX
    exact ⟨X, hc X hXc, hanc X (List.mem_cons_of_mem _ hXc), haX⟩

/-- **What one honest store gives** (`finalized_chain_of_reachable`), and every attestation of the
chain with an honest signer was signed before the cut. -/
theorem finalized_chain {P : Params} {ACP : Type} {acp₀ : ACP} {H : Set (Fin P.n)}
    {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP} (hr : FGLocalRun acp₀ H U tr)
    {y : Fin P.n} (hy : y ∈ H) (i : Nat) :
    ∃ c σ, P.fg.chainState c = some σ ∧ σ.F = (tr.store y i).F.root ∧
      (tr.store y i).F ∈ U ∧ (∀ X ∈ U, X.root ∈ P.fg.roots c → Compatible U X (tr.store y i).F) ∧
      (∀ a ∈ P.fg.chainAtts c, a.val ∈ H → ∃ k < i, tr.SignAt a.val k a) ∧
      ∃ B ∈ (tr.store y i).tree, ∀ a ∈ P.fg.chainAtts c,
        ∃ Y ∈ (tr.store y i).tree, (tr.store y i).Anc Y B ∧ a ∈ Y.fgPayload := by
  obtain ⟨c, σ, h₁, h₂, h₃, h₄, B, hB, h₅⟩ :=
    finalized_chain_of_reachable (store_reachable hr hy i) hr.coherent (hr.tree_subset y hy i)
  refine ⟨c, σ, h₁, h₂, h₃, h₄, fun a ha hav => ?_, B, hB, h₅⟩
  obtain ⟨X, hX, -, haX⟩ := h₅ a ha
  rcases tree_accepted hr hy hX with rfl | ⟨k, hk, hacc⟩
  · cases haX
  · obtain ⟨k', hk', hs⟩ := hr.unforgeable y hy k a ⟨_, hacc, haX⟩ hav
    exact ⟨k', by omega, hs⟩

end Consensus.Goldilocks.Store

end
