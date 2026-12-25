module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Params
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Local
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

public section

/-! # The tree that a store hands to the available chain

Accepting a block moves the frame forward, and the finalized block of a store is finalized by a
chain that the store holds. -/

/-! ## Goldilocks FG store: the frame (C0.2, the frame step, G0.4)

From the reachable-state statements: accepting a block moves `Σ.F` only to a descendant
(the finalized tip of the new block's chain, between the old tip and the block); the frame of
the new state is the frame step by the block; and the frame of a reachable state is well
formed (its tree, the accepted blocks above `Σ.F`, is finite, coherent and rooted, and the
fork-choice root `Σ.J` or `Σ.F` lies in it). -/

namespace Consensus.Goldilocks.Store

variable (P : Params) (ACP : Type)

/-- No accepted block names an unheld root as its parent. -/
private theorem parent_ne_of_none {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {r : Nat} (hn : st.blocks r = none) :
    ∀ V ∈ st.tree, V.parent ≠ some r := by
  intro V hV hp
  obtain ⟨-, -, -, hG⟩ := accepted_tree P ACP acp₀ st hr
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (hG V hV) with rfl | ⟨Z, -, hZ⟩
  · cases hp
  · have hZr : st.blocks Z.root = some Z := hZ.1
    rw [Option.some.inj (hZ.2.2.symm.trans hp), hn] at hZr
    cases hZr

/-- An accepted block keeps `Σ.F` or moves it to a descendant named by the block's state. -/
private theorem onBlock_F {P : Params} {ACP : Type} {st st' : Store P ACP}
    {B : NodeBlock P ACP} (h : st.onBlock B = some st') :
    st'.F = st.F ∨ (st'.blocks (st'.σ B.root).F = some st'.F ∧ st'.Anc st.F st'.F) := by
  obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := onBlock_eq_some h
  set st₁ : Store P ACP :=
    { st with blocks := Function.update st.blocks B.root (some B),
              σ := Function.update st.σ B.root σ' }
  obtain ⟨atts, he⟩ := addAtts_eq (updateFinality st₁ σ') B.fgPayload
  obtain ⟨hb, hσ, -, -, -, hF⟩ := updateFinality_spec st₁ σ'
  have ht : ({ updateFinality st₁ σ' with atts := atts } : Store P ACP).tree = st₁.tree :=
    tree_congr hb
  have h₁ : st₁.σ B.root = σ' := Function.update_self ..
  rw [he, Store.Anc, ht]
  simp only [hb, hσ, h₁]
  exact hF.imp id fun h => ⟨h.1, h.2.1⟩

/-- The frame step from the facts of an accepted block `B`: `T'` is the tree with `B`, which no
block of `T` names as its parent, and `F ⪯ F' ⪯ B` in `T'`. -/
private theorem frameStep_of {n : Nat} {FGP ACP : Type} {T T' : Set (Block n FGP ACP)}
    {B F F' : Block n FGP ACP} {v v' : Set (Block n FGP ACP)} (hT' : T' = insert B T)
    (hB : B ∉ T) (hX : ∀ V ∈ T, V.parent ≠ some B.root) (hBB : B.parent ≠ some B.root)
    (hF : F ∈ T) (hFB : Goldilocks.Anc T' F B) (hFF' : Goldilocks.Anc T' F F')
    (hF'B : Goldilocks.Anc T' F' B) :
    FrameStep ⟨{X | X ∈ T ∧ Goldilocks.Anc T F X}, F, v⟩ B
      ⟨{X | X ∈ T' ∧ Goldilocks.Anc T' F' X}, F', v'⟩ := by
  subst hT'
  have hR : insert B {X | X ∈ T ∧ Goldilocks.Anc T F X} =
      {Y | Y ∈ insert B T ∧ Goldilocks.Anc (insert B T) F Y} := by
    ext Y
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨hY, hFY⟩)
      · exact ⟨Or.inl rfl, hFB⟩
      · exact ⟨Or.inr hY, hFY.mono (Set.subset_insert _ _)⟩
    · rintro ⟨rfl | hY, hFY⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hY, hFY.of_insert hY hX⟩
  obtain ⟨Y, hFY, e⟩ := ((Relation.ReflTransGen.cases_tail_iff _ _ _).1 hFB).resolve_left
    fun h => hB (h ▸ hF)
  have hYT : Y ∈ T := e.1.resolve_left fun h => by subst h; exact hBB e.2.2
  refine ⟨fun h => hB h.1, ⟨Y, ⟨hYT, Anc.of_insert hFY hYT hX⟩, e.2.2⟩, ?_, ?_, ?_⟩ <;>
    dsimp only <;> rw [hR]
  · exact Anc.restrict .refl hFF'
  · exact Anc.restrict hFF' hF'B
  · ext X
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hXT, hF'X⟩
      exact ⟨⟨hXT, hFF'.trans hF'X⟩, Anc.restrict hFF' hF'X⟩
    · rintro ⟨hXT, hF'X⟩
      exact ⟨hXT.1, hF'X.mono fun _ h => h.1⟩

/-- **C0.2, the `Σ` half: the finalized tip moves only to descendants.** From a reachable FG
state, accepting a block moves `Σ.F` to a descendant (in the new tree), and processing an
attestation leaves it unchanged. It follows from `AcceptIsFrameStep` and `TreeGrows`, so it is
not a field of `FGStoreLocalAt`; the proofs use it as a lemma, and no statement reads it. -/
def FinalizedMonotone : Prop :=
  ∀ (acp₀ : ACP) (st : Store P ACP), st.Reachable acp₀ →
    (∀ B st', st.onBlock B = some st' → st'.Anc st.F st'.F) ∧
      ∀ a, (st.onAttestation a).F = st.F

theorem finalizedMonotone_iff : FinalizedMonotone P ACP ↔
    ∀ (acp₀ : ACP) (st : Store P ACP), st.Reachable acp₀ →
      (∀ B st', st.onBlock B = some st' → st'.Anc st.F st'.F) ∧
        ∀ a, (st.onAttestation a).F = st.F := Iff.rfl

/-- **C0.2, the `Σ` half** (`FinalizedMonotone`, unfolded). -/
theorem finalized_monotone (st : Store P ACP) :
    (∀ B st', st.onBlock B = some st' → st'.Anc st.F st'.F) ∧
      ∀ a, (st.onAttestation a).F = st.F := by
  refine ⟨fun B st' h => ?_, fun a => ?_⟩
  · rcases onBlock_F h with he | ⟨-, hFF'⟩
    · rw [he]
      exact .refl
    · exact hFF'
  · obtain ⟨atts, he⟩ := st.onAttestation_eq a
    rw [he]

/-- **The FG kernel of the frame step.** -/
theorem accept_is_frame_step : AcceptIsFrameStep P ACP := by
  intro acp₀ st hr
  refine ⟨fun B st' h => ?_, fun a => ?_⟩
  · obtain ⟨pr, -, hpr, hnew, hpr', hFB, -, -⟩ := onBlock_eq_some h
    have hr' : st'.Reachable acp₀ := hr.tail (Or.inl ⟨B, h⟩)
    have hT' : st'.tree = insert B st.tree := (tree_grows P ACP acp₀ st hr).1 B st' h
    have hF'B : st'.Anc st'.F B := by
      rcases onBlock_F h with he | ⟨hb, -⟩
      · rw [he, Store.Anc, hT']
        exact hFB
      · obtain ⟨-, ⟨X, hXT, hXr, hXB⟩, -⟩ :=
          entry_state_of_source P ACP acp₀ st' hr' B (hT' ▸ Set.mem_insert _ _)
        have hX : st'.blocks X.root = some X := hXT
        rw [hXr, hb] at hX
        obtain rfl := Option.some.inj hX
        exact hXB
    refine frameStep_of hT' (fun hB => by cases hnew.symm.trans hB) (parent_ne_of_none hr hnew)
      (fun he => ?_) (cache_invariants P ACP acp₀ st hr).1 (hT' ▸ hFB)
      ((finalized_monotone P ACP st).1 B st' h) hF'B
    rw [hpr, Option.some.injEq] at he
    rw [he, hnew] at hpr'
    cases hpr'
  · obtain ⟨atts, he⟩ := st.onAttestation_eq a
    rw [he]
    rfl

/-- **G0.4 (height).** -/
theorem frame_realization : FrameRealization P ACP := by
  intro acp₀ st hr
  obtain ⟨hfin, hcoh, -, -⟩ := accepted_tree P ACP acp₀ st hr
  obtain ⟨hF, -, -, -⟩ := cache_invariants P ACP acp₀ st hr
  exact ⟨hfin.subset (fun _ h => h.1), hcoh.mono (fun _ h => h.1),
    ⟨⟨hF, .refl⟩, fun _ hC => Anc.restrict .refl hC.2⟩, fun _ h => ⟨h.1, h.2.1⟩⟩

/-- A block at maximum state height is viable without a root condition. -/
theorem isViable_of_hmax_le {P : Params} {ACP : Type} {st : Store P ACP}
    {B : NodeBlock P ACP} (h : st.hmax ≤ (st.σ B.root).h) : st.IsViable B :=
  Or.inl h

end Consensus.Goldilocks.Store

/-! ## Goldilocks FG store: finalized safety (G1.4)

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

end Consensus.Goldilocks.Store

end
