module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The honest blocks of an ePBS run are coherent

Every block a node holds while honest is genesis or a wire proposal of the run: the node's final
tree contains it, and the provenance invariant ties it to a seen item object, a part of a
communicated object. Without an observed hash collision, wire proposals are determined by their
roots (`Family.wire_proposal_unique`), so roots are injective on the honest blocks; slots increase
along their parent edges because each tree is coherent. -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  (r : (epbsSystem ep V).Run) (hn : 0 < (pubOf r.1).n)

/-- A block of a node's final tree is genesis or a wire proposal of the run. -/
theorem final_block_prov {v : V} {B : Beacon (Fintype.card V)}
    (hB : B ∈ (r.2.stateBefore r.2.events.length v).st.node.fg.tree) :
    B = (sp ep r.1 hn).toParams.genesisBlock (epbsAC (sp ep r.1 hn)).genesisPayload ∨
      WireProposal ep r B := by
  have hv : r.2.key (r.2.ownKey v) = v := r.2.key.apply_symm_apply v
  rw [← hv] at hB
  rcases ((treeFrom_stateBefore r.2 (hn' := hn) r.2.events.length
      (r.2.key (r.2.ownKey v))).prov hB).cases with h | ⟨o, ho, i, hm, ha, hb⟩
  · exact Or.inl h
  · obtain ⟨w, τ, outer, hc, hp⟩ :=
      seen_communicated r (r.2.key (r.2.ownKey v)) r.2.events.length ho
    exact Or.inr ⟨w, τ, outer, hc, o, hp, i, hm, ha, hb⟩

/-- Roots are injective on the blocks of the nodes' final trees. -/
theorem final_root_injOn (hv : r.2.StructuralValid) (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Set.InjOn Block.root
      {B : Beacon (Fintype.card V) |
        ∃ v, B ∈ (r.2.stateBefore r.2.events.length v).st.node.fg.tree} := by
  intro B ⟨v, hB⟩ C ⟨w, hC⟩ he
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hg : ∀ (X : Beacon (Fintype.card V)), WireProposal ep r X →
      X.root ≠ ep.genesisRoot := by
    rintro X ⟨-, -, -, -, -, -, i, -, -, hX⟩
    rw [hX]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash i) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split_ifs <;> omega
  rcases final_block_prov r hn hB with hB' | hB' <;>
    rcases final_block_prov r hn hC with hC' | hC'
  · rw [hB', hC']
  · exact absurd (he.symm.trans (by rw [hB']; rfl)) (hg C hC')
  · exact absurd (he.trans (by rw [hC']; rfl)) (hg B hB')
  · exact wire_proposal_unique r hv hnc hB' hC' he

/-- **Coherence.** Without a hash collision, the blocks of all nodes' final trees form one tree:
roots are injective on them, and slots increase along their parent edges. Whether signatures were
forged does not matter. -/
theorem final_coherent (hv : r.2.StructuralValid) (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Coherent {B : Beacon (Fintype.card V) |
      ∃ v, B ∈ (r.2.stateBefore r.2.events.length v).st.node.fg.tree} := by
  have hroot := final_root_injOn r hv hnc
  refine ⟨hroot, fun B hB C ⟨v, hC⟩ hp => ?_⟩
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hr := fg_reachable r.2 hn (r.2.ownKey v) (offs r.2 hn r.2.events.length)
  change ((runTrace r.2 hn).projFG.state _ _).1.Reachable _ at hr
  rw [state_offs r.2 hn le_rfl, show r.2.key (r.2.ownKey v) = v from
    r.2.key.apply_symm_apply v] at hr
  obtain ⟨-, hcoh, -, hanc⟩ := Store.accepted_tree _ _ _ _ hr
  rcases Relation.ReflTransGen.cases_tail (hanc C hC) with hG | ⟨X, -, hX, -, hXC⟩
  · rw [hG] at hp; cases hp
  · obtain rfl : X = B := hroot ⟨v, hX⟩ hB (Option.some.inj (hXC.symm.trans hp))
    exact hcoh.2 X hX C hC hXC

/-- The blocks that nodes hold while honest are coherent (`final_coherent`). -/
theorem fg_coherent (hv : r.2.StructuralValid) (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Coherent ((runTrace r.2 hn).HonestBlocksAt (honestAt r.2)) := by
  have hsub : (runTrace r.2 hn).HonestBlocksAt (honestAt r.2) ⊆
      {B | ∃ v, B ∈ (r.2.stateBefore r.2.events.length v).st.node.fg.tree} := by
    rintro B ⟨y, i, -, -, -, -, hB⟩
    have hB' : B ∈ ((runTrace r.2 hn).projFG.store y i).tree := by
      change B ∈ ((runTrace r.2 hn).projFG.state y i).1.tree
      rw [projFG_state r.2 hn y i]
      exact hB
    exact ⟨_, fg_tree_final r.2 hn y i hB'⟩
  have h := final_coherent r hv hnc
  exact ⟨h.1.mono hsub, fun B hB C hC => h.2 B (hsub hB) C (hsub hC)⟩

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end
